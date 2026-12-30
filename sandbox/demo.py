#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""demo.py OUT NANO FILES: files with rights, and a power cut. OUT: with sandbox.efi and, from FILES/files/process/build.sh, p/save, p/cat, p/ls; FILES: a checkout of the branch keep_round1_files. In QEMU:
a program writes a file in the workspace (partition 3, FAT32); then it writes it again on a slow disk, and QEMU is killed (kill -9) after 1, 2, 3, .. blocks have come to the disk. Each time a new machine starts from that disk: `cat` must show the whole old or the whole new text, and nothing outside of the workspace may have changed. One of them goes on, for the picture OUT/demo.png. Only disk images, never a disk. UNPROVEN test glue."""
import os, shutil, signal, struct, sys, time, zlib
O, N, F = map(os.path.abspath, sys.argv[1:4]); H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import disk
from machine import Machine
FIRST, COUNT = disk.P[2]; a, z = FIRST * 512, (FIRST + COUNT) * 512; OLD, NEW = "the first text", "the second text, after which the power goes"; ME = "r:3 w:3 "
def picture(ppm, png):
    _, wh, _, b = open(ppm, "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); x0, x1, y0, y1 = 230, 1050, 100, 400; assert (w, h) == (1280, 800); b = b"".join(b[(y * w + x0) * 3:(y * w + x1) * 3] for y in range(y0, y1)); w, h = x1 - x0, y1 - y0      # the rest is black
    k = lambda t, d: struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
    open(png, "wb").write(b"\x89PNG\r\n\x1a\n" + k(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)) + k(b"IDAT", zlib.compress(b"".join(b"\0" + b[i * w * 3:i * w * 3 + w * 3] for i in range(h)), 9)) + k(b"IEND", b""))
def drive(img, more=""): return ["-drive", f"format=raw,file={img}{more}"]
def main():
    first, img = O + "/demo.first", O + "/demo.img"; disk.make(first, O + "/sandbox.efi", {n.upper(): open(f"{O}/p/{n}", "rb").read() for n in ("save", "add", "cat", "ls")}); disk.volume(first, 3, F + "/files/workspace.py")
    m = Machine(first)
    try: m.until("\n$ "); assert m.do(ME + "save note.txt " + OLD) == "" and m.do("r:3 cat note.txt") == OLD + "\n"
    finally: m.stop()
    before = open(first, "rb").read(); seen = {"old": 0, "new": 0}; k = 0; done = False
    while not done:
        k += 1; shutil.copy(first, img); m = Machine(None, drive=drive(img, ",throttling.iops-write=8")); last = before[a:z]; n = 0; t = time.time()
        try:
            m.until("\n$ "); m.send(ME + "save note.txt " + NEW + "\r")
            with open(img, "rb", buffering=0) as f:
                while n < k and not done:      # so many writes have been seen at the image; writes of the same bytes are not seen
                    assert time.time() - t < 90; f.seek(a); now = f.read(z - a); n += now != last; last = now; m.more(); done = m.text.count("\n$ ") > 0
            os.kill(m.p.pid, signal.SIGKILL); m.p.wait()
        finally: m.stop()
        b = open(img, "rb").read(); assert b[:a] == before[:a] and b[z:] == before[z:], "BAD  a block outside of the workspace has changed"
        m = Machine(img, ("-device", "VGA"))
        try:
            m.until("\n$ "); got = m.do("r:3 cat note.txt"); assert got in (OLD + "\n", NEW + "\n"), f"BAD  after {k} writes: {got!r}"; w = "old" if got == OLD + "\n" else "new"; seen[w] += 1; print(f"power cut after {n} visible writes{' (all are done)' if done else ''}: the whole {w} text", flush=True)
            if seen == {"old": 1, "new": 0}:      # the machine goes on
                assert m.do(ME + "save note.txt written after the power cut") == ""; assert m.do("r:3 cat note.txt") == "written after the power cut\n"; m.do("r:3 w:3 ls"); no = m.do("r:3 w:2 save note.txt into another partition"); assert "refused" in no, no; assert m.do("r:3 cat note.txt") == "written after the power cut\n"
                m.monitor(f"screendump {O}/demo.ppm"); time.sleep(.5); picture(O + "/demo.ppm", O + "/demo.png"); b = open(img, "rb").read(); assert b[:a] == before[:a] and b[z:] == before[z:]
        finally: m.stop()
    assert seen["old"] and seen["new"], seen; print(f"ok   {sum(seen.values())} power cuts: {seen}; nothing outside of partition 3 has changed; OUT/demo.png")
if __name__ == "__main__": main()
