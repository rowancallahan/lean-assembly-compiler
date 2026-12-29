#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""listing.py OUTDIR N [SEED]: `ls` and `cat` on disks made with mtools and then damaged, through the compiled programs and start/find.h under Linux, against a second reading of FAT32 in Python (from Microsoft's "FAT32 File System Specification", 1.03; the walk is nano's fat_model.py, written anew here for directories). UNPROVEN test glue."""
import os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from reader import reads
def name83(s): a, _, b = s.upper().partition("."); return a.encode().ljust(8) + b.encode().ljust(3)
def checksum(name):      # ChkSum of the specification
    s = 0
    for b in name: s = ((s & 1) << 7 | s >> 1) + b & 255
    return s
class Disk(bytes):      # its beginning; behind it are zeros up to `size`, and then nothing: reading there is a mistake of the program or of this reading
    size = 34 << 20
    def __getitem__(s, k):
        a, e = (k.start or 0, k.stop) if isinstance(k, slice) else (k, k + 1); assert 0 <= a and e <= s.size, "behind the end of the disk"
        x = bytes.__getitem__(s, slice(a, e)).ljust(e - a, b"\0"); return x if isinstance(k, slice) else x[0]
def refused(img):      # why it is not opened
    n = lambda a, k: int.from_bytes(img[a:a + k], "little")
    if n(510, 2) != 0xAA55 or n(11, 2) not in (512, 1024, 2048, 4096) or not img[16] or n(17, 2) or n(22, 2): return "no FAT32"
    return "its sectors are not 512 bytes long" if n(11, 2) != 512 else "it claims more sectors than it has" if n(32, 4) * 512 > img.size else None
def listing(img, path):      # path: "/", "sub/", "a/b/", or a file. The text, or None: not there or damaged
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, first, tab, total = img[13], n(14, 2), n(36, 4), n(32, 4); data = first + img[16] * tab
    if "\\" in path: return None      # no such name can be typed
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
    file = None; path, _, last = (path.rpartition("/") if path[-1:] not in ("", "/") else (path, "", "")); c = n(44, 4); shown = lambda e: e[0] != 0xE5 and not e[11] & 8
    def only(c, name):      # the entry with this name, if the directory is whole and there is exactly one
        es = list(entries(c)); a = [e for e in es[:-1] if shown(e) and e[:11] == name]; return a[0] if es[-1] is True and len(a) == 1 else None
    if any(s[0] == "." for s in (path + "/" + last).split("/") if s): return None      # nothing in front of the dot: this cannot be typed
    for name in [name83(s) for s in path.split("/") if s]:
        e = only(c, name)
        if e is None or not e[11] & 16: return None
        c = int.from_bytes(e[20:22], "little") << 16 | int.from_bytes(e[26:28], "little")
    if last:      # a file: as many clusters as its size needs, and then the chain must end
        e = only(c, name83(last))
        if e is None or e[11] & 16: return None
        size = int.from_bytes(e[28:32], "little"); c = int.from_bytes(e[20:22], "little") << 16 | int.from_bytes(e[26:28], "little"); out = b""
        chain = []; k = -(-size // (per * 512))
        if k > 65536: return None
        while len(chain) < k:
            if not 2 <= c < top: return None
            chain.append(c); c = n(first * 512 + 4 * c, 4) % 2 ** 28
        if size and c < 0x0FFFFFF8: return None
        if size > 900000: return BIG
        for c in chain:
            at = (data + (c - 2) * per) * 512; out += img[at:at + per * 512]
        return out[:size]
    es = list(entries(c)); out = b""
    if es.pop() is False: return None
    byte = lambda b: b"%c" % b if 32 < b < 127 and b not in b"./\\" and not 97 <= b <= 122 else b"\\x%02x" % b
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
def everything(img, p, look=None):      # `find`: all that is below the directory p, which ends in /. None: there is no such directory
    look = look or (lambda p: listing(img, p)); todo, left, room, out = [p], 1000, 500000, b""
    if look(p) is None: return None
    while todo:
        p = todo.pop(0); q = p.encode(); t = look(p); left -= 1; rows, new = [], []
        if t is None or len(t) > 500000: rows = [q + b" not looked into: cannot be opened, or takes too long\n"]
        else:
            for l in t.splitlines():
                what, name = l.split(b" ", 1); go = what == b"dir" and b"\\" not in name and len(q) + name.index(b"/") < 190
                if name[:6] == b"pieces": rows.append(q + b" " + l + b"\n"); continue
                if go: new.append((q + name[:name.index(b"/") + 1]).decode())
                rows.append(what + b" " + q + name + (b" not looked into" if what == b"dir" and not go else b"") + b"\n")
        todo += new
        if sum(map(len, rows)) <= room and (not todo or left): out += b"".join(rows); room -= sum(map(len, rows)); continue
        for r in rows:
            if len(r) > room: break
            out += r; room -= len(r)
        return out + b"stopped here: more than 500000 bytes, or 1000 directories\n"
    return out
BIG = b"too big"
def attack(R, b):      # somebody who knows FAT32: loops, directories in themselves, sizes that lie, files that share clusters, names that deceive
    n = lambda a, k: int.from_bytes(b[a:a + k], "little"); table = n(14, 2) * 512; data = table + b[16] * n(36, 4) * 512; per = b[13] * 512
    es = [a for a in range(data, data + 40 * 512, 32) if b[a] not in (0, 0xE5, 0x2E) and b[a + 11] in (0x10, 0x20)]; first = lambda a: n(a + 20, 2) << 16 | n(a + 26, 2)
    def put(a, k, x): b[a:a + k] = (x % 256 ** k).to_bytes(k, "little")
    def to(a, c): put(a + 20, 2, c >> 16); put(a + 26, 2, c & 0xFFFF)
    for _ in range(R.choice([1, 1, 2, 4])):
        a, o = R.choice(es), R.choice(es); chain = [c for c in [first(a)] if c]
        while chain and len(chain) < 50 and 2 <= n(table + 4 * chain[-1], 4) < 0x0FFFFFF7: chain.append(n(table + 4 * chain[-1], 4))
        chain = [c for c in chain if data + (c - 1) * per <= len(b)]; k = R.randrange(8)
        if k == 0 and chain:      # a loop; and in a directory no end in any of its clusters
            put(table + 4 * R.choice(chain), 4, R.choice(chain))
            if b[a + 11] == 0x10:
                for c in chain:
                    for e in range(data + (c - 2) * per, data + (c - 1) * per, 32): b[e] = b[e] or 0xE5
        elif k == 7 and chain and b[a + 11] == 0x10:      # the end is the last entry of a cluster, and the chain goes on
            c = R.choice(chain); put(table + 4 * c, 4, first(o))
            for e in range(data + (c - 2) * per, data + (c - 1) * per, 32): b[e] = b[e] or 0xE5
            b[data + (c - 1) * per - 32] = 0
        elif k == 1: b[a + 11] = 0x10; to(a, 2 + (a - data) // per)      # a directory that contains itself
        elif k == 2: b[a + 11] = 0x10; to(a, R.choice([0, 1, 2]))      # the root, or nothing
        elif k == 3: put(a + 28, 4, R.choice([0, 1, n(a + 28, 4) + 1, n(a + 28, 4) - 1, n(a + 28, 4) + 512, 900000, 900001, 2 ** 31, 2 ** 32 - 1]))
        elif k == 4: to(a, first(o))
        elif k == 5 and chain: put(table + 4 * R.choice(chain), 4, first(o))
        else: b[a:a + 11] = R.choice([b[o:o + 11], bytes(b[a:a + 11]).lower(), b"F0      TXT", b"f0      txt", b"a       TXT", b"\\X41    TXT", b"\\X41    TXT", b"F0 .TXT    ", b"        TXT", b"F0/F0   TXT", b"\xe2\x80\xaeF0  TXT", b"\x05F0     TXT", b"12 A TXT \n\r", b"..         ", b"1:/F0   TXT"])
def twin(R, b, path):      # a second entry beside one that the path names: the same name, or nearly; or one that does not count, because it is deleted or a label
    want = [x for x in (name83(s) for s in path.split("/") if s) if x]
    at = [a for a in range(16 * 512, len(b) - 32, 32) if bytes(b[a:a + 11]) in want and b[a + 11] in (0x10, 0x20)]
    if not at: return attack(R, b)
    a = R.choice(at); w = bytes(b[a:a + 11]); o = R.choice([o for o in range(a // 512 * 512, a // 512 * 512 + 512, 32) if o != a and b[o] != 0x2E])
    if b[o] == 0: o = min(o for o in range(a // 512 * 512, a // 512 * 512 + 512, 32) if b[o] == 0)
    b[o:o + 32] = b[a:a + 32]; k = R.randrange(6)
    if k == 2: b[o + 8:o + 11] = b"ZZ "
    elif k == 3: b[o + 11] = R.choice([8, 15, 0x28])
    elif k == 4: b[o] = 0xE5
    elif k == 5: b[a + 11] |= 1; b[o + 11] |= R.choice([1, 2, 4, 8])
def disk(R, img):      # some files and directories, one of them longer than a cluster
    sh = lambda *c, **k: subprocess.run(c, check=True, **k); open(img, "wb").truncate(34 << 20); sh("mformat", "-F", "-c", "1", "-T", str(34 * 2048), "-h", "16", "-s", "63", "-i", img, "::")
    sh("mmd", "-i", img, "::/sub", "::/sub/deep", "::/many"); os.makedirs(img + ".d"); fs = []
    for i in range(R.choice([3, 14, 30, 46, 60])): p = f"{img}.d/f{i}." + R.choice(["txt", "a", "a rather long name", "c"]); open(p, "wb").write(b"".join(b"%d in f%d\n" % (j, i) for j in range(300))[:R.randrange(2000)]); fs.append(p)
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
def one(i):
    R = random.Random(f"{SEED}/{i}"); ls = R.random() < .5; path = R.choice(["/", "/", "many/", "many/", "sub/", "sub/deep/", "nix/", "many/nix/", "sub/deep/deep/", R.choice(NAMES[i % len(BASE)]) + "/"] if ls else NAMES[i % len(BASE)] * (R.random() < .9) + ["sub/deep/deep/f0.txt", "\\x41.txt", "many/\\x41.txt"])
    find = ls and R.random() < .4
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        b = bytearray(BASE[i % len(BASE)]); k = R.choice([attack, attack, damage, twin]); k(R, b, path) if k is twin else k(R, b)
        if "\\" in path:      # a file with this name
            for a in [m.start() for m in re.finditer(rb"F\d+ +(TXT|A  |C  ) ", b)][::3]: b[a:a + 11] = b"\\X41    TXT"
        with open(d + "/img", "wb") as f: f.write(b); f.truncate(Disk.size)
        b = Disk(b); why = refused(b); fail, say = "", None
        if R.random() < .15:      # a disk with sectors that cannot be read. Then the answer may be right, or that it is not there, but nothing else
            at = R.choice([0, R.randrange(16, 40), R.randrange(1100, 1300)]); fail = f",512,{at},{at + R.choice([0, 0, 5, 200])}"
        cols, rows, cmd = 100, 100, "cat " + path if not ls else R.choice(["ls " + path, "ls " + path[:-1], "cat " + path]) if path != "/" else R.choice(["ls", "ls /", "cat /"])
        if find: cmd = R.choice(["find " + path, "find " + path[:-1], "cat " + path + "/"]) if path != "/" else R.choice(["find", "find /", "cat //"]); path += "/"; ls = False
        r = subprocess.run([O + "/host", O + "/w", d + "/img" + fail, str(cols), str(rows)], input=cmd.encode() + b"\r", capture_output=True, timeout=60)
    if r.returncode: return i, r.stderr      # no disk may stop the machine
    if fail[:6] == ",512,0": why = "its first sector cannot be read"
    want = None if why else everything(b, path[:-1]) if find else listing(b, path)
    if why and path == ("//" if find else "/"): want = b"" if why == "no FAT32" else b"1:/ not opened: " + why.encode() + b"\n"; ls = True
    z = 2 * rows * (cols + 2); s = r.stdout[-z:]; got = []
    if not ls and want is not None:      # the file, or that it is too big; and how much is not shown
        _, *l, _ = reads(s, cols); lost = lambda l: l == [(5, path.encode() + b": not there, there twice, damaged or slow; several disks: 1:/PATH", "")] or find and any(x[1].endswith(b" not looked into: cannot be opened, or takes too long") for x in l)
        if want is BIG: return l == [(5, path.encode() + b": more than 900000 bytes, or for sort 100000 lines", "")] or fail and lost(l) or (i, cmd, l, len(want))
        got = b"".join(t + b"\n" * (e != "%") for bar, t, e in l if bar == 4); rest = want[len(got):]
        return "a file" if want.startswith(got) and [x for x in l if x[0] != 4] == ([(6, b"%d more lines, %d bytes" % (rest.count(b"\n") + (rest[-1:] != b"\n"), len(rest)), "")] if rest else []) else "unreadable" if fail and lost(l) else (i, cmd, l, want)
    for k in range(rows):
        q = s[k * z // rows:(k + 1) * z // rows]
        if q[1] in (4, 5): got.append(bytes(q[j] for j in range(2, 2 * cols + 2, 2) if q[j + 1]))
    exp = [path.encode() + b": not there, there twice, damaged or slow; several disks: 1:/PATH"] if want is None else want.split(b"\n")[:-1]
    if fail and got == [path.encode() + b": not there, there twice, damaged or slow; several disks: 1:/PATH"]: return "unreadable"
    return why or bool(want) if got == exp else (i, cmd, got, exp)
if __name__ == "__main__":
    O, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1; BASE = []
    with tempfile.TemporaryDirectory() as d:
        for i in range(4): disk(random.Random(f"{SEED}/base{i}"), f"{d}/{i}"); BASE.append(open(f"{d}/{i}", "rb").read()[:4 << 20])      # the end is empty
    NAMES = [[at + l.split()[1].decode() for at in ("", "many/", "many/", "sub/deep/") for l in listing(b, at).split(b"\n")[:-1] if l[:4] != b"dir "] for b in BASE]
    with ThreadPoolExecutor(os.cpu_count()) as p: r = list(p.map(one, range(N)))
    bad = [x for x in r if isinstance(x, tuple)]
    if bad: sys.exit(f"BAD  {len(bad)} of {N}, the first: {bad[0]}")
    print(f"ok   {N} disks: {r.count(True)} listings, {r.count("a file")} files, {r.count(False)} not there or empty, as the second reading says; {r.count("unreadable")} with an unreadable sector; not opened: { {w: r.count(w) for w in r if isinstance(w, str) and w[:2] in ("it", "no")} }")
