#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""listing.py OUTDIR N [SEED [long]]: `ls` and `cat` on disks made with mtools and then damaged, through the compiled programs under Linux, with `long` only long names, most of them forged, against a second reading of FAT32 in Python (from Microsoft's "FAT32 File System Specification", 1.03; the walk is nano's fat_model.py, written anew here for directories). UNPROVEN test glue."""
import os, random, re, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from reader import reads
def look(b): return b"%c" % b if 32 < b < 127 and chr(b) not in "\"'*./:<>?\\|" and not 97 <= b <= 122 else b"\\x%02x" % b      # a byte of a short name in `ls`
def name83(s):      # the 11 bytes that a typed name stands for; b"" if for none: each byte must be typed as `ls` shows it, small letters for capitals
    def raw(p):
        out = b""
        while p:
            m = re.match(r"\\x([0-9a-f][0-9a-f])", p); c, k = (int(m[1], 16), 4) if m else (ord(p[0].upper()), 1)
            if look(c) != p[:k].upper().encode() and look(c) != p[:k].encode(): return None
            out += bytes([c]); p = p[k:]
        return out
    a, dot, b = s.partition("."); a, b = raw(a), raw(b); return a.ljust(8) + b.ljust(3) if a and b is not None and len(a) < 9 and len(b) < 4 else b""
def checksum(name):      # ChkSum of the specification
    s = 0
    for b in name: s = ((s & 1) << 7 | s >> 1) + b & 255
    return s
def longname(ps):      # what a line says of the pieces directly in front of its entry, in the order of the disk
    if not ps: return b""
    n = len(ps); u = struct.unpack(f"<{13 * n}H", b"".join(p[1:11] + p[14:26] + p[28:32] for p in ps[::-1])); z = u.index(0) if 0 in u else 13 * n
    if n > 20 or [p[0] for p in ps] != [n + 64, *range(n - 1, 0, -1)] or not 13 * n - 13 < z < 256 or set(u[z + 1:]) - {0xFFFF}: return b" long name damaged"
    return b" long '" + b"".join(b"%c" % c if 32 <= c < 127 and chr(c) not in "'/\\" else b"\\u%04x" % c for c in u[:z]) + b"'"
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
    front, lost = [], 0      # the pieces of a long name directly in front, all with one sum
    for e in es:
        if e[0] != 0xE5 and e[11] & 0x3F == 0x0F:
            if front and front[-1][13] != e[13]: lost += len(front); front = []
            front.append(e); continue
        if not shown(e) or front and front[-1][13] != checksum(e[:11]): lost += len(front); front = []
        if not shown(e): continue
        a, x = e[:8].rstrip(b" ") or b" ", e[8:11].rstrip(b" "); t = b"".join(map(look, a)) + (b"." + b"".join(map(look, x)) if x else b"")
        out += (b"dir " + t + b"/" if e[11] & 16 else b"%d " % int.from_bytes(e[28:32], "little") + t) + longname(front) + b"\n"; front = []
    lost += len(front); out += b"%d pieces of long names belong to nothing\n" % lost if lost else b""
    return out if len(out) <= 900000 else BIG
def everything(img, p, look=None):      # `find`: all that is below the directory p, which ends in /. None: there is no such directory
    look = look or (lambda p: listing(img, p)); todo, left, room, out = [p], 1000, 500000, b""
    if look(p) is None: return None
    while todo:
        p = todo.pop(0); q = p.encode(); t = look(p); left -= 1; rows, new = [], []
        if t is None or t is BIG or len(t) > 500000: rows = [q + b" not looked into: cannot be opened, or takes too long\n"]
        else:
            for l in t.splitlines():
                what, name = l.split(b" ", 1); go = what == b"dir" and b"\\" not in name[:name.index(b"/")] and len(q) + name.index(b"/") < 190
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
def pieces(R, short, n=0):      # a long name for this short one, in the order of the disk, made as Windows does it; the letters are often the ones that a deceiver takes
    n = n or (R.choice([1, 2, 5, 12, 13, 14, 25, 26, 27, 39, 40, 60, 100, 247, 248, 254, 255, 256, 257, 260]) if R.random() < .7 else R.randrange(1, 256)); odd = R.choice([0, 0, .1, 1])
    u = [R.choice([0x27, 0x2F, 0x5C, 0x202E, 0xFC, 0x0A, 0x0D, 0x1B, 7, 0x7F, 0x7E, 0x1F, 0x20, 0x80, 0xFF, 0x100, 0x127, 0x2027, 0xD800, 0xFFFF, 0xFFFE, 0x200B, 1]) if R.random() < odd else ord(R.choice("abcXYZ019 ._-~()")) for _ in range(n)]
    if R.random() < .15: x = [ord(c) for c in R.choice(["x' 12 OK.TXT", "OK.TXT", "F0.TXT", "x\n12 OK.TXT", "photo\u202egpj.exe", " not looked into", "' not looked into", "\\u0027", "a/b", "/", "'"])]; u[:len(x)] = x[:n] if R.random() < .5 else x
    k = -(-len(u) // 13); u = (u + [0] + [0xFFFF] * 12)[:13 * k]; b = struct.pack(f"<{13 * k}H", *u)
    return [bytearray([i + 1 + 64 * (i == k - 1)]) + b[26 * i:][:10] + bytes([15, 0, checksum(short)]) + b[26 * i + 10:][:12] + b"\0\0" + b[26 * i + 22:][:4] for i in range(k)][::-1]
def forge(R, ps, short):      # what somebody does who wants a wrong name to be shown, or a right one to look damaged
    i = R.randrange(len(ps)); q = ps[i]; k = R.randrange(18); at = [1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30]; other = pieces(R, short)
    if k == 0: del ps[i]      # a gap
    elif k == 1: q[0] ^= R.choice([1, 2, 0x40, 0x20, 0x80])
    elif k == 2: ps.insert(i, bytearray(q))      # one is there twice
    elif k == 3: ps.reverse()
    elif k == 4: q[13] = R.randrange(256)
    elif k == 5: q[0] = 0xE5
    elif k == 6: q[11] = R.choice([0x4F, 0x2F, 0x0E, 0x1F, 0x8F])
    elif k == 7: a = R.choice(at); q[a:a + 2] = R.choice([b"\0\0", b"\xff\xff", b"\0\1", b"\1\0", b"\xff\0"])      # the name ends early, or late, or what is behind its end
    elif k == 8: a = R.choice(at); ps[0][a:a + 2] = R.choice([b"\0\0", b"\xff\xff", b" \0"])
    elif k == 9: ps[:0] = other      # a whole second name in front, with the right sum
    elif k == 10: ps += other
    elif k == 11: ps[:] = other[:-1] + ps[-1:]      # mixed from two names
    elif k == 12:      # longer than any name may be
        for j, e in enumerate(ps[::-1]): e[0] = j + 1
        while len(ps) < R.choice([20, 21, 22, 32]): ps.insert(0, bytearray(ps[0][:0] + bytes([len(ps) + 1]) + q[1:])); ps[0][1:11] = b"a\0" * 5; ps[0][14:26] = b"b\0" * 6; ps[0][28:32] = b"c\0" * 2
        ps[0][0] |= 64
    elif k == 13: ps.append(bytearray(short + b"\x08" + bytes(20)))      # a label between the name and its entry
    elif k == 14: q[12] = 1; q[26] = 1      # bytes that mean nothing
    elif k == 16:      # a piece too many: the name ends in front of it
        for j, e in enumerate(ps[::-1]):
            e[0] = j + 1
            for a in at:
                if j + 1 == len(ps) and e[a:a + 2] in (b"\0\0", b"\xff\xff"): e[a:a + 2] = b"x\0"
        x = b"\0\0" + b"\xff" * 24; ps.insert(0, bytearray(bytes([len(ps) + 65]) + x[:10] + bytes([15, 0, q[13]]) + x[10:22] + b"\0\0" + x[22:]))
    elif k == 15: ps[:0] = [bytearray(e) for e in other]; ps[0][13] ^= 1
    else: q[0] = 0x40 if R.random() < .5 else R.randrange(1, 256)
    return ps
def names(R, b, big=False):      # directories full of long names; big: one with about 900000 bytes of text
    n = lambda a, k: int.from_bytes(b[a:a + k], "little"); table = n(14, 2) * 512; data = table + b[16] * n(36, 4) * 512; per = b[13] * 512; far = 3000
    for d in [2] + [n(a + 26, 2) for a in range(data, data + 40 * 512, 32) if b[a] not in (0, 0xE5, 0x2E) and b[a + 11] == 0x10]:
        if d == 2 and R.random() < .5 and not big: continue
        new = []; size = 0; most = 897000 + R.randrange(4000)
        while size < most if big else len(new) < 16 * R.randrange(1, 9):
            short = b"".join(bytes([R.choice(b"AB01~_")]) for _ in range(R.choice([1, 6, 8]))).ljust(8) + R.choice([b"TXT", b"   ", b"EXE", b"\xff\n'"])
            if R.random() < .1: short = b"F0      TXT"
            if big: short = b"AAAAAAAATXT"
            ps = pieces(R, short)
            if big and R.random() < .95:      # no letter that stands for itself, so that it gets long
                ps = pieces(R, short, R.choice([248, 254, 255]))      # not longer: with damaged names the directory gets so large that it is refused as slow
                for e in ps[1:]: e[1:11] = b"\xfc\0" * 5; e[14:26] = b"\xfc\0" * 6; e[28:32] = b"\xfc\0" * 2
            elif R.random() < .67:
                for _ in range(R.choice([1, 1, 2])): ps = forge(R, ps, short) if ps else ps
            e = bytearray(short + bytes([0x20 if big else R.choice([0x20, 0x20, 0x20, 0x10, 1, 8])]) + bytes(16) + struct.pack("<I", 7 if big else R.choice([0, 7, 1234, 2 ** 32 - 1])))
            if R.random() < .05 and not big: e[0] = 0xE5
            new += ps + [e]; size += len(longname(ps)) + 15 if big else 0
        c, where = d, []      # its clusters; then more of them, far behind the others
        while len(where) < 40 and 2 <= c < 0x0FFFFFF7: where.append(c); c = n(table + 4 * c, 4)
        old = [b[data + (c - 2) * per + a:][:32] for c in where for a in range(0, per, 32)]; old = [e for e in old if e[0]]; k = 0 if d == 2 else 2
        if big: old = old[:k]
        elif R.random() < .7: k = R.randrange(k, len(old) + 1)      # also in the middle of a name
        all_ = b"".join(old[:k] + new + old[k:])
        while len(where) * per <= len(all_): where.append(far); far += 1
        all_ = all_.ljust(len(where) * per, b"\0"); end = data + (max(where) - 1) * per; b.extend(bytes(max(0, end - len(b))))
        for i, c in enumerate(where):
            b[data + (c - 2) * per:data + (c - 1) * per] = all_[i * per:(i + 1) * per]; b[table + 4 * c:table + 4 * c + 4] = struct.pack("<I", where[i + 1] if i + 1 < len(where) else 0x0FFFFFFF)
        if big: return
def odd(R, b, a, o):      # a short name for the entry at a that deceives, or is hard to type; o: another one
    return R.choice([bytes(b[o:o + 11]), bytes(b[a:a + 11]).lower(), b"F0      TXT", b"f0      txt", b"a       TXT", b"\\X41    TXT", b"\\X41    TXT", b"F0 .TXT    ", b"        TXT", b"F0/F0   TXT", b"\xe2\x80\xaeF0  TXT", b"\x05F0     TXT", b"12 A TXT \n\r", b"..         ", b"1:/F0   TXT", b"1:F0    TXT", b"F0:     TXT", b"DON'T   TXT", b"F0|WC   TXT", b"F0<F1      ", b"*       TXT", b"F?      TXT", b" F0     T T", b"           ", b"        X  ", b"M\x9aLLER  TXT", b"A\0B     TXT", b"F0\x08\x08\x08\x08  TXT", b"\x1b[2J    TXT", b"A\\X41   TXT", b"F0      TXT"[:R.randrange(1, 9)] + bytes(R.randrange(256) for _ in range(11)), bytes(R.randrange(1, 256) for _ in range(11))][:None])[:11]
def renamed(R, b):      # directories with many such names
    n = lambda a, k: int.from_bytes(b[a:a + k], "little"); data = n(14, 2) * 512 + b[16] * n(36, 4) * 512; es = [a for a in range(data, data + 40 * 512, 32) if b[a] not in (0, 0xE5, 0x2E) and b[a + 11] in (0x10, 0x20)]
    for a in R.sample(es, max(1, len(es) * R.choice([1, 3, 6]) // 8)): b[a:a + 11] = odd(R, b, a, R.choice(es))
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
        else: b[a:a + 11] = odd(R, b, a, o)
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
    R = random.Random(f"{SEED}/{i}"); ls = LONG or R.random() < .5; path = R.choice(["/", "/", "many/", "many/", "sub/", "sub/deep/", "nix/", "many/nix/", "sub/deep/deep/", R.choice(NAMES[i % len(BASE)]) + "/"] if ls else NAMES[i % len(BASE)] * (R.random() < .9) + ["sub/deep/deep/f0.txt", "\\x41.txt", "many/\\x41.txt"])
    find = ls and R.random() < .4
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        b = bytearray(BASE[i % len(BASE)]); k = R.choice([attack, attack, damage, twin, renamed, renamed, names, names, names]); k = R.choice([names, names, renamed]) if LONG else k; big = k is names and i % 40 == 0
        if big: ls = True; path = "/"
        k(R, b, path) if k is twin else k(R, b, big) if big else k(R, b)
        if "\\" in path:      # a file with this name
            for a in [m.start() for m in re.finditer(rb"F\d+ +(TXT|A  |C  ) ", b)][::3]: b[a:a + 11] = b"\\X41    TXT"
        if R.random() < .4 and not big and not refused(Disk(b)):      # a name as `ls` shows it on this very disk, or nearly
            at = R.choice(["", "", "many/", "sub/"]); some = [l.split(b" ")[:2] for l in (listing(Disk(b), at or "/") or b"").split(b"\n") if l.count(b" ") and b"pieces" not in l]; odd = [l for l in some if b"\\" in l[1]]
            if some:
                what, name = R.choice(odd if odd and R.random() < .8 else some); path = at + name.decode()
                if R.random() < .15: q = R.randrange(len(at), len(path)); path = path[:q] + ("\\x%02x" % ord(path[q]) if path[q] not in "\\/." else path[q]) + path[q + 1:]      # another spelling of a letter: refused
                if what == b"dir": ls = True
                elif ls: ls = find = False
                if "\\" in path and R.random() < .2: q = path.index("\\"); path = R.choice([path[:q] + "\\x" + path[q + 2:].upper(), path[:q + 3], path[:q + 1] + path[q:], path[:q] + path[q + 1:], path[:q + 1] + "X" + path[q + 2:]])
                path = path if what != b"dir" or path[-1] == "/" else path + "/"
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
    if why and path == ("//" if find else "/"): want = b"" if why == "no FAT32" else b"1:/ not opened: " + why.encode() + b"\n"
    lost = path.encode() + b": not there, there twice, damaged or slow; several disks: 1:/PATH"; _, *l, _ = reads(r.stdout[-2 * rows * (cols + 2):], cols)
    if want is None or fail and l == [(5, lost, "")]: return "unreadable" if want is not None else why or False if l == [(5, lost, "")] else (i, cmd, l, want)
    if want is BIG: return True if l == [(5, path.encode() + b": more than 900000 bytes, or for sort 100000 lines", "")] else (i, cmd, l, len(want))
    got = b"".join(t + b"\n" * (e != "%") for bar, t, e in l if bar == 4); rest = want[len(got):]      # the text; and how much of it is not shown
    if want.startswith(got) and [x for x in l if x[0] != 4] == ([(6, b"%d more lines, %d bytes: Ctrl-F" % (rest.count(b"\n") + (rest[-1:] != b"\n"), len(rest)), "")] if rest else []): return why or (bool(want) if ls else "a file with a mark in its name" if "\\" in path else "a file")
    return "unreadable" if fail and find and any(x[1].endswith(b" not looked into: cannot be opened, or takes too long") for x in l) else (i, cmd, l, want)
if __name__ == "__main__":
    O, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1; LONG = sys.argv[4:] == ["long"]; BASE = []
    with tempfile.TemporaryDirectory() as d:
        for i in range(4): disk(random.Random(f"{SEED}/base{i}"), f"{d}/{i}"); BASE.append(open(f"{d}/{i}", "rb").read()[:4 << 20])      # the end is empty
    NAMES = [[at + l.split()[1].decode() for at in ("", "many/", "many/", "sub/deep/") for l in listing(b, at).split(b"\n")[:-1] if l[:4] != b"dir "] for b in BASE]
    r = []; p = ThreadPoolExecutor(os.cpu_count())
    for x in p.map(one, range(N)):
        if isinstance(x, tuple): p.shutdown(cancel_futures=True); sys.exit(f"BAD  {x}"[:3000])
        r.append(x)
    print(f"ok   {N} disks: {r.count(True)} listings, {r.count("a file")} files, {r.count("a file with a mark in its name")} with a mark in the name, {r.count(False)} not there or empty, as the second reading says; {r.count("unreadable")} with an unreadable sector; not opened: { {w: r.count(w) for w in r if isinstance(w, str) and w[:2] in ("it", "no")} }")
