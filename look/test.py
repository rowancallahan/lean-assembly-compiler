#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT NANO [PICTURES]: paint.lean, made by nano's compiler into RISC-V and run by nano's runner, against a second drawing of the same rows in Python: every pixel, each font, size, look and scale.
OUT is the folder of sandbox/build.sh (nanorun, jx86.bin). With PICTURES: each look as a picture there. Needs Pillow."""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from PIL import Image
H = os.path.dirname(os.path.abspath(__file__)); O, N = map(os.path.abspath, sys.argv[1:3]); S = O + "/s"; V = N + "/Testing/nano/v2self"
FONTS = "jetbrains", "slab", "hack"; SIZES = {"normal": (10, 22), "large": (14, 32), "huge": (20, 44)}; LOOKS = "dark", "light", "contrast"
# kind -> ink, ground; written a second time, from the table of Solarized
B = dict(b03="002b36", b02="073642", b01="586e75", b00="657b83", b0="839496", b1="93a1a1", b2="eee8d5", b3="fdf6e3", yellow="b58900", red="dc322f", blue="268bd2")
def pairs(ink, ground, panel, cursor): return [(c, ground) for c in ink[:6]] + [(ink[6], panel), (ground, cursor)]
P = {"dark": pairs([B[k] for k in ("b0", "b1", "blue", "yellow", "red", "b1", "b1")], B["b03"], B["b02"], B["b1"]),
     "light": pairs([B[k] for k in ("b00", "b01", "blue", "yellow", "red", "b01", "b01")], B["b3"], B["b2"], B["b01"]),
     "contrast": pairs(["f2f2f2", "ffffff", "6cb6ff", "ffd75f", "ff7b72", "ffffff", "ffffff"], "0a0a0a", "303030", "f2f2f2")}
rgb = lambda h: tuple(bytes.fromhex(h))
def glyphs(font, size):
    cw, ch = SIZES[size]; im = Image.open(f"{H}/fonts/{font}-{size}.pgm"); assert im.size == (95 * cw, ch) and im.mode == "L"; return [im.crop((i * cw, 0, (i + 1) * cw, ch)) for i in range(95)]
G = {(f, s): glyphs(f, s) for f in FONTS for s in SIZES}
def reference(font, size, look, scale, cells):
    cw, ch = SIZES[size]; out = bytearray()
    for y in range(ch * scale):
        for letter, kind in cells:
            fg, bg = map(rgb, P[look][kind]); g = G[font, size][ord(letter) - 32]
            for x in range(cw * scale):
                a = g.getpixel((x // scale, y // scale)); r, gr, b = ((f * a + k * (255 - a)) // 255 for f, k in zip(fg, bg)); out += bytes((b, gr, r, 0))
    return bytes(out)
def paint(inp):
    with tempfile.TemporaryDirectory() as t:
        open(t + "/i", "wb").write(inp); subprocess.run([S + "/nanorun", S + "/paint.rv", t + "/i", t + "/o", "1024"], check=True, stderr=subprocess.DEVNULL); return open(t + "/o", "rb").read()
def ask(font, size, look, scale, cells):
    cw, ch = SIZES[size]; f = b"".join(g.tobytes() for g in G[font, size])
    return len(cells).to_bytes(2, "big") + bytes((cw, ch, scale, LOOKS.index(look), 0)) + f + bytes(x for l, k in cells for x in (ord(l), k))
def compiled():
    os.makedirs(S, exist_ok=True); open(S + "/paint.lean", "w").write(open(H + "/paint.lean").read())
    subprocess.run([S + "/nanorun", V + "/B2.bin", S + "/paint.lean", S + "/paint.rv", "1024"], stderr=subprocess.DEVNULL); assert os.path.getsize(S + "/paint.rv"), "nano refuses paint.lean"
    subprocess.run([S + "/nanorun", S + "/jx86.bin", S + "/paint.rv", S + "/paint.x86", "1024"], check=True, stderr=subprocess.DEVNULL); assert os.path.getsize(S + "/paint.x86")
    return os.path.getsize(S + "/paint.x86")
ALL = [(chr(32 + i), i % 8) for i in range(95)]      # every letter, and every kind
def one(a):
    font, size, look, scale = a; got = paint(ask(*a, ALL)); want = reference(*a, ALL); assert got == want, (a, len(got), len(want), next((i for i, (x, y) in enumerate(zip(got, want)) if x != y), None)); return 1
def bad(cells_or_input): assert paint(cells_or_input) == b"", "a wrong input was painted"
def screen(font, size, look, cols=72):      # a sample screen as the system will lay it out: title, margins, lines, cursor
    cw, ch = SIZES[size]; lines = [[(" lean box", 6)], [], [("sandbox: type `r:1 w:2 NAME WORDS`. Ctrl-C stops it", 0)], [("$ ", 2), ("r:2 cat notes.txt", 1)], [("pear 3", 0)], [("apple 1", 0)], [("the quick brown fox 0O1lI {}[]() <=> != ~ -> |", 0)],
        [("$ ", 2), ("r:2 w:3 HOSTILE write", 1)], [("stopped", 4), (": it wrote what it may not write", 5)], [("$ ", 2), ("count", 1)], [("status", 3), (" 2", 5)], [("$ ", 2), ("look " + look + " " + font + " " + size, 1), (" ", 7)]]
    m = cw; img = Image.new("RGB", (cols * cw + 2 * m, len(lines) * ch + ch // 2), rgb(P[look][0][1]))
    for n, l in enumerate(lines):
        cells = [(c, k) for t, k in l for c in t]; cells += [(" ", 6 if n == 0 else 0)] * (cols - len(cells)); px = paint(ask(font, size, look, 1, cells))
        row = Image.frombuffer("RGB", (cols * cw, ch), px, "raw", "BGRX", 0, 1)
        if n == 0: img.paste(Image.new("RGB", (img.width, ch), rgb(P[look][6][1])), (0, 0))
        img.paste(row, (m, n * ch))
    return img
def contrast():
    def lum(h):
        c = [x / 255 for x in bytes.fromhex(h)]; c = [x / 12.92 if x <= .04045 else ((x + .055) / 1.055) ** 2.4 for x in c]; return .2126 * c[0] + .7152 * c[1] + .0722 * c[2]
    for l in LOOKS: print(l, "contrast by kind 0..7:", " ".join(f"{(max(lum(a), lum(b)) + .05) / (min(lum(a), lum(b)) + .05):.1f}" for a, b in P[l]))
print("paint.x86:", compiled(), "bytes")
with ThreadPoolExecutor(os.cpu_count()) as p: n = sum(p.map(one, [(f, s, l, k) for f in FONTS for s in SIZES for l in LOOKS for k in (1, 2)]))
good = ask("hack", "normal", "dark", 1, [("a", 0)]); bad(good[:-2] + b"\x1b\0"); bad(good[:-1] + b"\x08"); bad(good + b"a"); bad(good[:4] + b"\x03" + good[5:])
assert paint(bytes((0, 0, 0, 0, 1, 1, 1, 0, 3, 0, 2, 6))) == bytes.fromhex("d5e8ee00") * 6
print(n, "rows of 95 letters equal to the second drawing; 4 wrong inputs give nothing"); contrast()
if len(sys.argv) > 3:
    os.makedirs(sys.argv[3], exist_ok=True)
    for l in LOOKS: screen("jetbrains", "large", l).save(f"{sys.argv[3]}/{l}.png")
    sheet = [[screen(f, s, "dark", 56) for f in FONTS] for s in SIZES]; w = [max(r[i].width for r in sheet) for i in range(len(FONTS))]; h = [r[0].height for r in sheet]
    img = Image.new("RGB", (sum(w) + 8 * len(FONTS) - 8, sum(h) + 16), (128, 128, 128))
    for j, r in enumerate(sheet):
        for i, s in enumerate(r): img.paste(s, (sum(w[:i]) + 8 * i, sum(h[:j]) + 8 * j))
    img.save(sys.argv[3] + "/fonts.png")
