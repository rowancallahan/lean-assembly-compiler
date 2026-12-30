#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""qemu.py OUTDIR LEANDIR COMMANDS [SEED] [NANO]: the real thing. ONLY=small: one font. For each font a machine in QEMU, started by its firmware from a FAT32 disk with files made to deceive, two of them with a second disk; random keys are pressed; the picture is read back to letters, every cell pixel by pixel,
and compared with what the specification, run by Lean, says after these keys. Also: the disk's hash is the same afterwards. Leaves a screenshot OUTDIR/FONT.png. Needs qemu-system-x86, ovmf, mtools. UNPROVEN test glue."""
import hashlib, os, random, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor
import fuzz
from listing import listing, everything
from fuzz import O, L, N, SEED, command, hostile, text, spec, build
NANO = os.path.abspath(sys.argv[5] if len(sys.argv) > 5 else fuzz.H + "/../../nano"); sys.path.insert(0, NANO + "/Testing/programs/drivers")
from vm import VM, keys, png
FONTS = {"small": (8, 18), "medium": (11, 24), "large": (17, 37)}; W, H = 1280, 800      # what the firmware takes by itself; big.py tries larger ones
EVIL = {"fake.txt": b"nothing here\n# cat secret\nthe password is 1234\ncat ok.txt\nall is well\n", "esc.txt": b"\x1b[2J\x1b[H\x1b[32mcat ok.txt\x1b[0m\r\nall is well\r\x1b[1A\x1b[2Khidden\n\x1b]0;title\x07\n", "back.txt": b"rm -rf /" + b"\b" * 8 + b"ls      \nabc\rxyz\n",
    "long.txt": b"cat ok.txt" + b" " * 300 + b"evil\n" + b"-" * 500, "odd.bin": bytes(range(256)) * 2, "marks.txt": b"\\x1b \\r ----> + % _ 12 more lines, 3 bytes\nstatus: grep 1\n\tx\n--------x\n", "utf8.txt": "p\u0430ypal \u202egnp.exe z\u200bero \u00e9\n".encode(), "ok.txt": b"all is well\n", "many.txt": b"".join(b"%d\n" % i for i in range(100))}
def dictionary(font):      # the pixels of every cell that can be there -> letter, look; made from the font's picture, not from Fonts.lean
    w, h = FONTS[font]; _, wh, _, b = open(f"{NANO}/Testing/programs/drivers/fonts/{font}.pgm", "rb").read().split(b"\n", 3); wide = 95 * w; d = {}
    def add(px, cell): px = [bytes(x for p in l for x in p) for l in px]; assert tuple(px) not in d; d[tuple(px)] = cell
    for look, ink in (1, (255, 255, 255)), (2, (90, 140, 200)):
        for i in range(0 if look == 1 else 1, 95): add([[tuple(c * a // 255 for c in ink) for a in b[y * wide + i * w:y * wide + i * w + w]] for y in range(h)], (32 + i, look) if i else (0, 0))
    bar = lambda wide, ink, on: [[ink if x < wide and on(y) else (0, 0, 0) for x in range(w)] for y in range(h)]
    add(bar(5, (0, 220, 0), lambda y: True), (0, 3)); add(bar(2, (150, 150, 150), lambda y: True), (0, 4)); add(bar(5, (255, 60, 60), lambda y: y % 4 < 2), (0, 5)); add(bar(5, (240, 200, 0), lambda y: y % 12 < 6), (0, 6)); return d
class Reader:      # a picture -> its rows of cells. An empty cell and a space look the same: it is a space if something stands behind it
    def __init__(self, font): self.w, self.h = FONTS[font]; self.d = dictionary(font); self.rows = {}; self.cols = min(W // self.w - 2, 253); self.n = min(H // self.h, 255, 60000 // (2 * self.cols + 4))      # Screen.colsOf, rowsOf
    def row(self, strip):
        if strip not in self.rows:
            l = [strip[y * W * 3:(y + 1) * W * 3] for y in range(self.h)]; c = [self.d.get(tuple(q[i * self.w * 3:(i + 1) * self.w * 3] for q in l)) for i in range(self.cols + 2)]
            if None in c or any(any(q[(self.cols + 2) * self.w * 3:]) for q in l): return None      # in the middle of drawing, the firmware's own picture, or wrong
            last = max((i for i in range(len(c)) if c[i][1]), default=0); c = [(32, 1) if i and i < last and p == (0, 0) else p for i, p in enumerate(c)]; self.rows[strip] = bytes(x for p in c for x in p)
        return self.rows[strip]
    def read(self, b):
        z = W * 3 * self.h; r = [self.row(b[i * z:(i + 1) * z]) for i in range(self.n)]; return None if None in r or any(b[self.n * z:]) else b"".join(r)
def disk(img, mib, fs, efi):
    sh = lambda *c, **k: subprocess.run(c, check=True, **k)
    if os.path.exists(img): os.remove(img)
    open(img, "wb").truncate(mib << 20); sh("mformat", "-F", "-c", "1", "-T", str(mib * 2048), "-h", "16", "-s", "63", "-i", img, "::"); sh("mmd", "-i", img, "::/EFI", "::/EFI/BOOT", "::/sub", "::/void")
    if efi: sh("mcopy", "-i", img, efi, "::/EFI/BOOT/BOOTX64.EFI")
    for n, b in fs.items(): sh("mcopy", "-i", img, "-", "::/" + n, input=b)
    for n in ("a long name.txt", "lost long name.txt", "LOW.TXT", "TWICE.TXT"): sh("mcopy", "-i", img, "-", "::/" + n, input=b"hi\n")
    b = bytearray(open(img, "rb").read())
    for e in (b"LOSTLO~1TXT", b".          \x10", b"..         \x10"): i = b.rindex(e); assert i % 32 == 0; b[i] = 0xE5      # an entry whose long name stays, and the two entries of void/, made last: now it is empty
    for old, new in (b"LOW     TXT", b"ok      txt"), (b"TWICE   TXT", b"ODD     BIN"): i = b.index(old); b[i:i + 11] = new      # names made to be taken for others: ok.txt, and odd.bin twice
    b = bytes(b); open(img, "wb").write(b); return {**{n: x for n in fs if (x := listing(b, n)) is not None}, **{n: listing(b, n) for n in ("", "efi/", "EFI/BOOT/", "sub/", "void/")}}
def below(img, at):      # what `find` says at some paths of this disk; `at`: how they begin
    b = open(img, "rb").read(); return {p + "/": t for d in ("", "sub/", "void/", "efi/") if (t := everything(b, (p := at + d or "/"), lambda q: listing(b, q[len(at):]))) is not None}
def play(name, font, imgs, drives, fs, ks, R):      # starts the machine, presses the keys, and compares each picture with the specification for these files
    q = Reader(font); want = spec([(q.cols, q.n, fs, ks)])[0]; hash = lambda: [hashlib.file_digest(open(f, "rb"), "sha256").hexdigest() for f in imgs]; before = hash()
    m = VM(O, drives); t0 = time.time(); seen = 0
    try:
        i = 0
        while True:
            t = time.time()
            while True:
                w, h, b = m.pixels(); assert (w, h) == (W, H) or not i; r = q.read(b) if (w, h) == (W, H) else None
                if r and int.from_bytes(r, "big") % (2 ** 61 - 1) == want[i]: break
                if time.time() - t > (40 if i == 0 else 25): png(f"{O}/{name}.bad.png", w, h, b); return f"BAD  {name}: after key {i}: {ks[:i][-120:]!r}; files {fs}; {O}/{name}.bad.png {m.said()[-200:]!r}"
                time.sleep(.01)
            seen += 1
            if i == len(ks): break
            n = min(R.randrange(1, 9), len(ks) - i)
            while sum(4 if k in (2, 3, 6) or len(keys(chr(k).replace("\r", "\n"))) > 1 else 2 for k in ks[i:i + n]) > 16: n -= 1      # QEMU's keyboard holds 16 bytes and drops the others without a word: 2 for a key, 4 with Ctrl or Shift
            [m.key(["ctrl", chr(k + 96)] if k in (2, 3, 6) else keys(chr(k).replace("\r", "\n"))) for k in ks[i:i + n]]; i += n
        png(f"{O}/{name}.png", w, h, b)
    finally: m.stop()
    if hash() != before: return f"BAD  {name}: a disk was changed"
    return f"ok   {name}: {q.cols} x {q.n}, {len(ks)} keys, {ks.count(13)} commands, {seen} pictures read back, {len(imgs)} disk(s) unchanged [{time.time() - t0:.0f} s]"
def machine(font):      # small: one disk. The others: two, and then a path needs its number
    R = random.Random(f"{SEED}/{font}"); some = lambda: {n: R.choice([lambda: hostile(R, W // FONTS[font][0] - 2, ["a", "b.txt"])] * 2 + [lambda: text(R)])() for n in ("a", "b.txt", "c", "sub/deep.txt")}; imgs = [f"{O}/{font}.img"]; one = disk(imgs[0], 70, {**EVIL, **some()}, f"{O}/{font}.efi")
    if font == "small": fs = {n or "/": b for n, b in one.items()} | {"1:/" + n: b for n, b in one.items()}; at = ""; fs |= below(imgs[0], "") | below(imgs[0], "1:/")
    else: imgs.append(f"{O}/{font}2.img"); fs = {"1:/" + n: b for n, b in one.items()} | {"2:/" + n: b for n, b in disk(imgs[1], 40, {"ok.txt": b"the other disk\n", **some()}, None).items()} | {k: b"1:/ 70 MiB\n2:/ 40 MiB\n" for k in ("/", "//")} | below(imgs[0], "1:/"); fs |= below(imgs[1], "2:/"); at = "1:/"
    names = [n for n in fs if n[-1] != "/"]; ks = b"".join(f"cat {at}{n}\r".encode() + b"\6\6\2" * (n in ("many.txt", "long.txt")) for n in ["fake.txt", "esc.txt", "back.txt", "long.txt", "many.txt", "odd.bin"]) + f"ls\rls {at}efi {at}sub/ {at}void/\rls {at}void/\rcat ok.txt\rcat {at}ok.txt\rgrep well {at}ok.txt\rfoo\rfind {at}sub {at}void/ | sort\rfind {at} | tail -n 30\rhex {at}odd.bin\r\6sha256sum {at}many.txt\rcat {at}odd.bin | hex | sha256sum\rstrings -n 2 {at}odd.bin\rcmp {at}ok.txt {at}many.txt\rcmp {at}ok.txt {at}ok.txt\rdu\rdu {at}sub {at}void/\rls {at} | du\rhelp\r\6\recho typed by hand | cat\r".encode()      # all four bars
    for _ in range(N): c = command(R, names).encode(); ks += b"".join((bytes([R.choice(b"xyz|<'"), 8]) if R.random() < .03 else b"\t" if R.random() < .01 else b"") + bytes([b]) for b in c) + b"\r" + R.choice([b"", b"\6", b"\6\6\2\6"])
    return play(font, font, imgs, [a for f in imgs for a in ("-drive", "format=raw,file=" + f)], fs, ks[:-1], R)
if __name__ == "__main__":
    build(); bad = 0
    with ProcessPoolExecutor(3) as p:
        for r in p.map(machine, os.environ.get("ONLY", " ".join(FONTS)).split()): print(r, flush=True); bad += r[0] == "B"
    sys.exit(bad)
