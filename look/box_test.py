#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""box_test.py NANO: record 17 of sandbox/base.lean in QEMU. `sys` does not use it yet, so a copy of sys.lean is given records at its start. Checked: the pixels on the screen (from memory, from the screen itself, the letters loaded at the start),
the serial line still speaks, and a rectangle out of the screen or of the memory stops the machine. Then the time, under QEMU, of one line of paint and of one scroll at 3840 x 2160. About 2 minutes. Only disk images. UNPROVEN test glue."""
import os, shutil, subprocess, sys, tempfile, time
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(H); N = os.path.abspath(sys.argv[1]); sys.path.insert(0, R + "/sandbox"); import disk
from machine import Machine
START = "prompt x (note x (say x 2 0 7 (cp x (bLK x + 16) (lIM x) 272 (ce x 26 l (ce x 27 z o)))))"
def rect(a, x, y, w, h, o): return f"rcd x 17 ({a}) ({x | y << 16}) ({w | h << 16}) ({o})"
def built(t, name, records, before=""):      # a system whose sys emits `records` (an expression around `o`) before its first words
    r = f"{t}/{name}"; [shutil.copytree(f"{R}/{d}", f"{r}/{d}") for d in ("sandbox", "start", "look", "files")]
    s = open(r + "/sandbox/sys.lean").read(); assert s.count(START) == 1 and s.count("\ndef limits ") == 1
    s = s.replace(START, START.replace("(ce x 27 z o)", f"(ce x 27 z ({records}))")).replace("\ndef limits ", before + "\ndef limits "); open(r + "/sandbox/sys.lean", "w").write(s)
    subprocess.run([r + "/sandbox/build.sh", r + "/out", N], check=True, stdout=subprocess.DEVNULL); img = r + "/d"; disk.make(img, r + "/out/sandbox.efi", {}); return img, r + "/out"
def screen(m, t):
    m.monitor(f"screendump {t}/s.ppm"); magic, wh, top, b = open(t + "/s.ppm", "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); return w, h, lambda x, y: tuple(b[3 * (y * w + x):3 * (y * w + x) + 3])
PIXELS = [(255, 0, 0), (0, 255, 0), (0, 0, 255), (255, 255, 255)]      # as red, green, blue
def good(t):      # records are done from the inside out: what is written inside stands first
    o = "pk x 0x1307900 0x0000FF0000FF0000 (pk x 0x1307908 0x00FFFFFF000000FF (o))"
    o = rect("0x1307900", 100, 100, 4, 1, o); o = rect(100 | 100 << 16 | 1 << 31, 600, 99, 4, 1, o)      # from memory; one line from the screen, upwards
    o = rect("0x1380000 + 10 * 22 * 33", 300, 50, 10, 22, o)
    o = rect("0x1380000", 100, 500, 200, 180, o); o = rect(100 | 500 << 16 | 1 << 31, 100, 456, 200, 180, o)      # letters, then moved up into themselves
    img, out = built(t, "good", o); m = Machine(img)
    try:
        m.until("\n$ ", 120); w, h, at = screen(m, t)
        for x, y in (100, 100), (600, 99): assert [at(x + i, y) for i in range(4)] == PIXELS, (x, y, [at(x + i, y) for i in range(4)])
        f = open(out + "/s/fonts.bin", "rb").read(); px = lambda i: (f[4 * i + 2], f[4 * i + 1], f[4 * i])
        for y in range(22):
            for x in range(10): assert at(300 + x, 50 + y) == px(10 * 22 * 33 // 4 + y * 10 + x), (x, y)
        assert sum(px(i) != (0, 0, 0) for i in range(200)) > 20
        for y in range(180): assert [at(100 + x, 456 + y) for x in range(200)] == [px(200 * y + x) for x in range(200)], ("moved", y)
        assert at(600, 600) == (0, 0, 0) and m.do("nothing") == "no such file: a name in the first directory of partition 1\n"
        assert screen(m, t)[2](600, 12) == (0, 0, 0), "the firmware still writes on the screen"
    finally: m.stop()
    print(f"ok   a screen of {w} x {h}: rectangles from memory and from the screen, the letters, and the serial line")
def stops(t, name, records):
    img, _ = built(t, name, records); m = Machine(img, may_stop=True)
    try: m.until("STOP", 120)
    finally: m.stop()
    print("ok   stops:", name)
def times(t):
    W, H4 = 3840, 2160; cw, ch = 20, 44; n = W // cw; font = 95 * cw * ch; total = 7 + font + 2 * n      # jetbrains huge is at 95 * (10 * 22 + 14 * 32) of the letters
    head = int.from_bytes(bytes((0, n, cw, ch, 1, 0, 0, 0)), "little")      # the 7 bytes before the letters; the 8th is written over by them
    cells = "o"
    for i in range(0, 2 * n, 8): cells = f"pk x {7 + font + i} 0x0061006100610061 ({cells})"
    made = f"pk x 0 {head} (cp x {0x1380000 + 95 * (10 * 22 + 14 * 32)} 7 {font} ({cells}))"      # the cells, the letters, the 7 bytes
    before = f"\ndef paintline (x : List UInt8) (o : List UInt8) : List UInt8 := {rect('0x200000', 0, 100, W, ch, f'run x 6 {total} ({made})')}\n"
    k = 20; mark = lambda inner: f"say x 23 0 7 ({inner})"
    body = mark(rect("0x200000", 0, 100, 1, 1, "o"))      # a first rectangle, after which the words go to the serial line, and a mark
    for i in range(k): body = rect(1 << 31 | (ch + H4 // 3) << 16, 0, ch, W, H4 - ch - H4 // 3, body)
    body = mark(body)
    for i in range(k): body = f"paintline x ({body})"
    body = mark(body)
    img, _ = built(t, "times", body, before); m = Machine(img, ("-vga", "none", "-device", f"VGA,xres={W},yres={H4},vgamem_mb=64,refresh_rate=50000"), drive=("-drive", f"format=raw,file={img}"))
    try:
        word = "this file is empty\n".replace("\n", "\r\n"); m.until(word, 120); a = time.time(); m.until(word, 120); b = time.time(); m.until(word, 120); c = time.time()
        w, h, at = screen(m, t); assert (w, h) == (W, H4), (w, h)
    finally: m.stop()
    print(f"one line of {n} letters, {W} x {ch}: painted and put on the screen in {1000 * (c - b) / k:.0f} ms; one scroll of {W} x {H4 - ch - H4 // 3}: {1000 * (b - a) / k:.0f} ms (QEMU without KVM: {os.access('/dev/kvm', os.W_OK) is False})")
with tempfile.TemporaryDirectory() as t:
    good(t); stops(t, "right-of-the-screen", rect("0x1307900", 1278, 0, 4, 1, "o")); stops(t, "below-the-screen", rect(1 << 31, 0, 799, 4, 2, "o")); stops(t, "behind-the-memory", rect("0x11FFFFFC", 0, 0, 2, 1, "o")); stops(t, "downwards", rect(1 << 31, 0, 1, 4, 1, "o")); times(t)
