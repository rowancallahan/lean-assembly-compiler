#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""files.py NANO > FILES: all that the programs read beside the state, as nano/desk.lean describes it from 512 on: two fonts of nano (JetBrains Mono, OFL), the table of files, a clock, a picture computed here, texts."""
import math, os, struct, sys
BEGIN = 512
def font(nano, n):
    magic, wh, top, b = open(f"{nano}/Testing/programs/drivers/fonts/{n}.pgm", "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); c = w // 95
    return bytes([c, h]) + b"".join(b[y * w + i * c:y * w + i * c + c] for i in range(95) for y in range(h))
def pack(small, large, files):      # files: name, kind, bytes; the first one is the list itself
    assert files[0][1] == 0 and 2 <= len(files) <= 256; o = bytearray(16) + small; big = BEGIN + len(o); o += large; table = BEGIN + len(o); o += bytes(20 * len(files))
    for i, (name, kind, b) in enumerate(files):
        assert all(32 <= c < 127 for c in name); n = BEGIN + len(o); o += name; d = BEGIN + len(o)
        if kind == 3:      # a text: how many lines, where each begins, and where one more would; then the text
            l = b.split(b"\n"); l = l[:-1] if l[-1] == b"" else l; assert len(l) < 4096; a = d + 4 * len(l) + 8; o += struct.pack("<I", len(l))
            for s in l: o += struct.pack("<I", a); a += len(s) + 1
            o += struct.pack("<I", a) + b      # the bytes as they are; one more than the end if the last newline is missing
        else: o += b
        at = table - BEGIN + 20 * i; o[at:at + 20] = struct.pack("<5I", kind, n, len(name), d, BEGIN + len(o) - d)
    o[:16] = struct.pack("<4I", big, table, len(files), BEGIN + len(o)); assert BEGIN + len(o) <= 1 << 20; return bytes(o)
def ppm(w, h, f): return b"P6\n%d %d\n255\n" % (w, h) + bytes(min(255, max(0, int(c))) for y in range(h) for x in range(w) for c in f(x, y))
def hills(x, y, w=480, h=300):      # an evening: sky, sun, three rows of hills, water
    sea = 235
    if y >= sea: r = hills(x + int(3 * math.sin(y * .9) + 2 * math.sin(y * 2.3 + x * .05)), 2 * sea - y - 1); return tuple(c * .62 + d for c, d in zip(r, (4, 10, 26)))
    for k, (base, high, col) in enumerate(((212, 13, (22, 24, 44)), (185, 26, (58, 44, 84)), (160, 40, (112, 72, 118)))):
        if y > base - high * (math.sin(x * .013 * (k + 1) + 2 * k) + .45 * math.sin(x * .041 + 5 * k) + .2 * math.sin(x * .11 + k)): return tuple(c + (y - base) * .25 for c in col)
    t = y / 200; d = math.hypot(x - 330, y - 92); glow = 120 * math.exp(-d / 60); r = (40 + 215 * t + glow, 50 + 110 * t + glow * .75, 110 + 10 * t + glow * .3)
    return (255, 236, 190) if d < 24 else r
KEYS = b"""A tiling window manager in Lean, compiled by nano.
One process, started by the firmware; the programs are built in.

  Tab       the next pane
  Ctrl-V    split: side by side
  Ctrl-S    split: one below the other
  Ctrl-W    close the pane
  Ctrl-X    swap with the next pane

  j k       down, up       q  back to the list
  Enter     open           space b  a page
  h l       left, right    + -  a picture larger, smaller

A pane is a function: place -> colour. Only the manager puts
pixels, and it knows where the pane ends.
"""
MARKS = b"a\ttab\n\t\ttwo\nspaces at the end   \n   \nWindows\r\nhidden\rtext\n\x1b[2Jan escape\nplain \\x1b\n" + "K\u00e4se \u2192 \u202egnp.exe".encode() + b"\n" + bytes(range(256)).replace(b"\n", b"") + b"\nno newline at the end"      # what a file can hold to deceive
def standard(nano):
    here = os.path.dirname(os.path.abspath(__file__)); lic = open(here + "/../LICENSE", "rb").read()
    return pack(font(nano, "small"), font(nano, "large"), [(b"files", 0, b""), (b"clock", 1, b""), (b"evening.ppm", 2, ppm(480, 300, hills)), (b"keys.txt", 3, KEYS), (b"license.txt", 3, lic), (b"marks.bin", 3, MARKS),
        (b"step.lean", 3, open(here + "/nano/step.lean", "rb").read())])
if __name__ == "__main__": sys.stdout.buffer.write(standard(sys.argv[1]))
