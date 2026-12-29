#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""listing.py OUTDIR N [SEED]: `ls` on disks made with mtools and then damaged, through the compiled programs and start/find.h under Linux, against a second reading of FAT32 in Python (from Microsoft's "FAT32 File System Specification", 1.03; the walk is nano's fat_model.py, written anew here for directories). UNPROVEN test glue."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
def name83(s): a, _, b = s.upper().partition("."); return a.encode().ljust(8) + b.encode().ljust(3)
def checksum(name):      # ChkSum of the specification
    s = 0
    for b in name: s = ((s & 1) << 7 | s >> 1) + b & 255
    return s
def listing(img, path):      # path: "/", "sub/", "a/b/". The text, or None: not there or damaged
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, first, tab, total = img[13], n(14, 2), n(36, 4), n(32, 4); data = first + img[16] * tab
    if n(510, 2) != 0xAA55 or n(11, 2) != 512 or n(17, 2) or n(22, 2) or per not in (1, 2, 4, 8, 16, 32, 64, 128) or data >= total or not img[16]: return None
    top = min((total - data) // per + 2, tab * 128, 0x0FFFFFF7)
    def entries(c):      # up to the end; the last thing given is True if the end was found, False if the disk is damaged
        for _ in range(4096):
            if not 2 <= c < top: yield False; return
            at = (data + (c - 2) * per) * 512
            for a in range(at, at + per * 512, 32):
                if img[a] == 0: yield True; return
                yield img[a:a + 32]
            c = n(first * 512 + 4 * c, 4) % 2 ** 28
            if c >= 0x0FFFFFF8: yield True; return
        yield False
    c = n(44, 4); shown = lambda e: e[0] != 0xE5 and not e[11] & 8
    for name in [name83(s) for s in path.split("/") if s]:
        e = next((e for e in entries(c) if isinstance(e, bytes) and shown(e) and e[:11] == name), None)
        if e is None or not e[11] & 16: return None
        c = int.from_bytes(e[20:22], "little") << 16 | int.from_bytes(e[26:28], "little")
    es = list(entries(c)); out = b""
    if es.pop() is False: return None
    byte = lambda b: b"%c" % b if 32 < b < 127 and b not in b"./\\" else b"\\x%02x" % b
    front, lost = [], 0      # the sums of the pieces of a long name directly in front
    for e in es:
        if e[0] != 0xE5 and e[11] & 0x3F == 0x0F:
            if front and front[-1] != e[13]: lost += len(front); front = []
            front.append(e[13]); continue
        long = shown(e) and front != [] and front[-1] == checksum(e[:11]); lost += 0 if long else len(front); front = []
        if not shown(e): continue
        a, x = e[:8].rstrip(b" "), e[8:11].rstrip(b" "); t = b"".join(map(byte, a)) + (b"." + b"".join(map(byte, x)) if x else b"")
        out += (b"dir " + t + b"/" if e[11] & 16 else b"%d " % int.from_bytes(e[28:32], "little") + t) + (b" long name" if long else b"") + b"\n"
    lost += len(front)
    return out + (b"%d pieces of long names belong to nothing\n" % lost if lost else b"")
def disk(R, img):      # some files and directories, one of them longer than a cluster
    sh = lambda *c, **k: subprocess.run(c, check=True, **k); open(img, "wb").truncate(34 << 20); sh("mformat", "-F", "-c", "1", "-T", str(34 * 2048), "-h", "16", "-s", "63", "-i", img, "::")
    sh("mmd", "-i", img, "::/sub", "::/sub/deep", "::/many"); os.makedirs(img + ".d"); fs = []
    for i in range(R.choice([3, 14, 30, 46, 60])): p = f"{img}.d/f{i}." + R.choice(["txt", "a", "long name", "c"]); open(p, "wb").write(b"x" * R.randrange(2000)); fs.append(p)
    sh("mcopy", "-i", img, *fs, "::/many"); sh("mcopy", "-i", img, *fs[:3], "::/"); sh("mcopy", "-i", img, fs[0], "::/sub/deep"); sh("mdel", "-i", img, "::/many/f1*"); subprocess.run(["rm", "-r", img + ".d"], check=True)
def damage(R, b):      # b: the disk, a bytearray. Places that matter: the first sector, the table, the directories
    n = lambda a, k: int.from_bytes(b[a:a + k], "little"); table = n(14, 2) * 512; data = table + b[16] * n(36, 4) * 512
    for _ in range(R.choice([0, 1, 1, 3, 20])):
        k = R.random()
        if k < .15: a = R.randrange(11, 48)
        elif k < .45: a = table + R.randrange(4 * 12)
        elif k < .55: b[table + 4 * R.randrange(2, 12)] = R.randrange(0xf5, 0x100); continue      # the numbers around the end of a chain
        elif k < .7: b[data + 32 * R.randrange(20 * 16) + 11] ^= 1 << R.randrange(8); continue      # attributes
        elif k < .77:      # a piece of a long name: its sum, its kind, or the entry behind it
            at = [a for a in range(data, data + 20 * 512, 32) if b[a] not in (0, 0xE5) and b[a + 11] == 15]
            if at: a = R.choice(at); a, x = R.choice([(a + 13, R.randrange(256)), (a + 11, 0x4F), (a + 11, 0x0E), (a, 0xE5), (a + 32, 0xE5), (a + 32, 0x41), (a + 43, 8), (a + 43, 15)]); b[a] = x
            continue
        elif k < .85:      # a directory without an end in its cluster
            for a in range(data + 512 * (c := R.randrange(4)), data + 512 * c + 512, 32): b[a] = b[a] or 0xE5
            if R.random() < .5: b[table + 4 * (c + 2)] = R.randrange(0xf5, 0x100)      # and a number around the end of a chain
            continue
        else: a = data + R.randrange(20 * 512); a = a // 32 * 32 + R.choice([0, 1, 7, 8, 9, 11, 11, 20, 26, 27, 28, 31]) if R.random() < .8 else a
        b[a] = R.choice([0, 1, 2, 3, 5, 8, 0x10, 0x20, 0x2e, 0x2f, 0x0a, 0x0d, 0x1b, 0x5c, 0xe5, 0xff, 0xf8, R.randrange(256)])
STOPS = {"a sector behind the end of the disk's file": b"fseek", "more than 1 MiB read": b"n + 516"}      # the machine stops, and shows nothing
def one(i):
    R = random.Random(f"{SEED}/{i}"); path = R.choice(["/", "/", "many/", "many/", "sub/", "sub/deep/", "nix/", "many/nix/", "sub/deep/f0.txt/"])
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        b = bytearray(BASE[i % len(BASE)]); damage(R, b); open(d + "/img", "wb").write(b); b = bytes(b)
        cols, rows, cmd = 100, 100, R.choice(["ls " + path, "ls " + path[:-1], "cat " + path]) if path != "/" else R.choice(["ls", "ls /", "cat /"])
        r = subprocess.run([O + "/host", O + "/w", d + "/img", str(cols), str(rows)], input=cmd.encode() + b"\r", capture_output=True)
    if r.returncode: return next((why for why, m in STOPS.items() if m in r.stderr), (i, r.stderr))
    try: want = listing(b, path)
    except IndexError: return i, "the program gave an answer without a sector that the second reading needs, behind the end of the disk's file"
    z = 2 * rows * (cols + 2); s = r.stdout[-z:]; got = []
    for k in range(rows):
        q = s[k * z // rows:(k + 1) * z // rows]
        if q[1] in (4, 5): got.append(bytes(q[j] for j in range(2, 2 * cols + 2, 2) if q[j + 1]))
    exp = [(path if cmd != "cat /" else "/").encode() + b": not there, or damaged; several disks: 1:/PATH"] if want is None else want.split(b"\n")[:-1]
    return bool(want) if got == exp else (i, cmd, got, exp)
if __name__ == "__main__":
    O, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1; BASE = []
    with tempfile.TemporaryDirectory() as d:
        for i in range(4): disk(random.Random(f"{SEED}/base{i}"), f"{d}/{i}"); BASE.append(open(f"{d}/{i}", "rb").read()[:4 << 20])      # the end is empty
    with ThreadPoolExecutor(os.cpu_count()) as p: r = list(p.map(one, range(N)))
    bad = [x for x in r if isinstance(x, tuple)]
    if bad: sys.exit(f"BAD  {len(bad)} of {N}, the first: {bad[0]}")
    print(f"ok   {N} disks: {r.count(True)} listings, {r.count(False)} refused or empty, as the second reading says; stopped: { {w: r.count(w) for w in STOPS} }")
