#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""crash.py SERVER N [SEED]: the operations of files/Change.lean (OPS="write delete": only these) on N small disk images, two of three hostile, each with up to three operations. SERVER: the program of files_host.sh.
After every prefix of the writes, and after random subsets of the writes between two flushes, a second reading of FAT32, written here, must find the old tree or the new one, a sound disk, and all other bytes of the directories as they were; fsck.fat may find lost clusters, or pieces of the long name of an entry that is gone, and nothing else; mtools must read the file; the reader of the specification must agree. Between two operations a hostile program may change the disk, or the power may go. NANO="HOST CODE": the nano program, run by files_host, must give the same answer and the same orders, byte for byte; PROC="HOST DIR": the same for the processes of files/process, run by process_host, and `cat` and `cp` there, and what they do when the disk reports an error; with ONLY=1 nothing else is looked at, which is faster; HARM=K: only this kind of damage. UNPROVEN test glue."""
import collections, os, random, re, struct, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
END = 0x0FFFFFF8; OPS = os.environ.get("OPS", "write append delete rename mkdir rmdir").split(); DOTS = (b".          ", b"..         ")
def checksum(a):
    s = 0
    for b in a: s = ((s & 1) << 7 | s >> 1) + b & 255
    return s
class Bad(Exception): pass
class Fat:      # a reading of the disk, from Microsoft's specification and the definitions of spec/Files.lean
    def __init__(f, d):
        u = f.u = lambda a, n: int.from_bytes(d[a:a + n], "little"); f.d = bytes(d); f.per, f.table, f.copies, f.long, f.total, f.root = d[13], u(14, 2), d[16], u(36, 4), u(32, 4), u(44, 4); f.data = f.table + f.copies * f.long; f.why = None
        if u(510, 2) != 0xAA55 or u(11, 2) != 512 or u(17, 2) or u(22, 2) or f.per not in (1, 2, 4, 8, 16, 32, 64, 128) or f.data >= f.total or not f.copies: f.why = "no FAT32"
        elif f.total * 512 > len(d) or not f.table or f.copies > 2 or u(40, 4): f.why = "outside"
        if f.why: return
        f.top = min((f.total - f.data) // f.per + 2, f.long * 128, 0x0FFFFFF7)
        try: f.walk()
        except Bad as e: f.why = str(e)
    def next(f, c): return f.u(f.table * 512 + 4 * c, 4) & 0x0FFFFFFF
    def at(f, c): return (f.data + (c - 2) * f.per) * 512
    def chain(f, c, k=None):
        l = []
        while k is None or len(l) < k:
            if not 2 <= c < f.top or len(l) == 4096 and k is None: raise Bad("chain")
            l.append(c); f.used[c] += 1
            if f.used[c] > 1: raise Bad("twice")
            c = f.next(c)
            if k is None and c >= END: return l
        if c < END: raise Bad("chain goes on")
        return l
    def walk(f):
        f.used = collections.Counter(); f.tree = {(): None}; f.dirs = {}; f.inside = {}; f.twice = set(); f.where = {}; todo = [((), f.root)]
        while todo:
            p, c = todo.pop(0); cs = f.chain(c); places = [f.at(c) + i for c in cs for i in range(0, f.per * 512, 32)]; f.dirs[p] = (cs, places); names = collections.Counter(); es = []
            for a in places:
                e = f.d[a:a + 32]
                if e[0] == 0: break
                if e[0] == 0xE5 or e[11] & 8 or e[:11] in DOTS: continue
                es.append((a, e)); names[e[:11]] += 1
            f.inside[p] = len(es)
            for a, e in es:
                size = f.u(a + 28, 4); c = f.u(a + 26, 2) | f.u(a + 20, 2) << 16; q = p + (bytes(e[:11]),); one = names[e[:11]] == 1 and not any(q[:i] in f.twice for i in range(1, len(q)))
                if names[e[:11]] > 1: f.twice.add(q)
                if e[11] & 16: todo.append((q, c)); body = None
                else:
                    if not size and c: raise Bad("empty with a cluster")
                    body = b"".join(f.d[f.at(k):f.at(k) + f.per * 512] for k in f.chain(c, -(-size // (f.per * 512))))[:size] if size else b""
                if one: f.tree[q] = body; f.where[q] = a
    def free(f): return sum(f.next(c) == 0 for c in range(2, f.top))
BASES = {}
def base(per, kb, copies=2):
    if (per, kb, copies) not in BASES:
        with tempfile.TemporaryDirectory() as t: subprocess.run(["mkfs.fat", "-F", "32", "-s", str(per), "-f", str(copies), "-C", t + "/b", str(kb)], check=True, capture_output=True); b = bytearray(open(t + "/b", "rb").read())
        for o in 0, 6 * 512:      # mkfs.fat writes a small number of sectors to the old field, which FAT32 does not have
            if b[o + 19:o + 21] != b"\0\0": b[o + 32:o + 36] = b[o + 19:o + 21] + b"\0\0"; b[o + 19:o + 21] = b"\0\0"
        BASES[per, kb, copies] = bytes(b)
    return bytearray(BASES[per, kb, copies])
def name(R): return "".join(R.choice("ABCDEFGH123_-") for _ in range(R.randrange(1, 9))) + R.choice(["", ".T", ".TXT", ".BIN"])
def raw(s): a, _, b = s.partition("."); return a.encode().ljust(8) + b.encode().ljust(3)
ODD = lambda a: not re.fullmatch(rb"[!-~]{1,8} *", a[:8]) or not re.fullmatch(rb"[!-~]* *", a[8:]) or re.search(rb"[a-z\"*+,./:;<=>?\[\\\]|]", a)      # not a name for the library
def typed(p): return "/".join("=" + a.hex() for a in p) if any(ODD(a) or b"/" in a for a in p) else "/".join((a[:8].rstrip() + (b"." + a[8:].rstrip() if a[8:].rstrip() else b"")).decode() for a in p)
class Make:      # an ordinary disk with a random tree, clusters in any order
    def __init__(m, R, wild=False):
        m.R = R; m.wild = wild; m.per = R.choice([1, 1, 1, 2, 8]); m.d = base(m.per, R.choice([256, 1024]), R.choice([2, 2, 2, 1])); m.f = Fat(m.d); m.pool = list(range(3, m.f.top)); R.shuffle(m.pool); m.pool = m.pool if R.random() < .7 else sorted(m.pool, reverse=True); m.rest = R.choice([0, 1, 2, 3, 5]) if R.random() < .3 else 40
        for c in m.pool: m.d[m.f.at(c):m.f.at(c) + m.per * 512] = R.randbytes(m.per * 512)      # free is not empty
        m.fill(m.f.root, None, 0)
        if m.rest < 40:      # nearly full
            c = m.pool[m.rest:]; m.pool = m.pool[:m.rest]
            if c: m.add(b"BIG     XXX", 0x20, m.link(c), len(c) * m.per * 512)
        m.d[1000:1004] = struct.pack("<I", Fat(m.d).free())
    def link(m, cs):
        for c, n in zip(cs, cs[1:] + [0x0FFFFFFF]):
            for k in range(m.f.copies): struct.pack_into("<I", m.d, (m.f.table + k * m.f.long) * 512 + 4 * c, n)
        return cs[0]
    def take(m, k): x = m.pool[-k:]; del m.pool[-k:]; return x
    def entry(m, a, mark, c, size): R = m.R; return a + bytes([mark, 0, R.randrange(200)]) + struct.pack("<HHHHHHHI", R.randrange(1 << 11), 0x5A21, 0x5A21, c >> 16, R.randrange(1 << 11), 0x5A21, c & 65535, size)
    def add(m, a, mark, c, size):      # at the end of the root, if there is room
        q = [x for x in Fat(m.d).dirs[()][1] if not m.d[x]]
        if q: m.d[q[0]:q[0] + 32] = m.entry(a, mark, c, size)
        else: assert c; m.unlink(c)      # no room for its name
    def unlink(m, c):
        while c < END:
            n = Fat.next(m.f, c)
            for k in range(m.f.copies): struct.pack_into("<I", m.d, (m.f.table + k * m.f.long) * 512 + 4 * c, 0)
            c = n
    def fill(m, c, up, deep):
        R = m.R; es = [] if up is None else [m.entry(DOTS[0], 16, c, 0), m.entry(DOTS[1], 16, up, 0)]; names = set(); slots = m.per * 16
        for _ in range(R.choice([0, 3, 6, 12, 40]) if R.random() < .7 else R.choice([slots, 2 * slots])):
            a = raw(name(R))
            if a in names or len(m.pool) < 60: continue
            names.add(a)
            if R.random() < .2: es.append(b"\xe5" + m.entry(a, 32, 0, 0)[1:]); continue
            if R.random() < .3:
                k = R.choice([1, 2, 3, R.randrange(1, 21), 20, R.randrange(20, 45) if m.wild else 20])
                for i in range(k, 0, -1): es.append(bytes([i | 64 * (i == k)]) + b"x\0y\0z\0a\0b\0" + bytes([15, 0, checksum(a)]) + (b"c\0d\0e\0\0\0" + b"\xff" * 4 + b"\0\0" + b"\xff" * 4 if i == k else b"c\0d\0e\0f\0g\0h\0" + b"\0\0" + b"i\0j\0"))
            if R.random() < .2 and deep < 3: s = m.take(1)[0]; es.append(m.entry(a, 16, s, 0)); m.link([s]); m.fill(s, 0 if up is None else c, deep + 1); continue
            size = R.choice([0, 1, 511, 512, 513, R.randrange(4000), R.randrange(9000)]); k = -(-size // (m.per * 512)); cs = m.take(k) if k else []
            for x in cs: m.d[m.f.at(x):m.f.at(x) + m.per * 512] = R.randbytes(m.per * 512)
            es.append(m.entry(a, R.choice([32, 0, 1, 6]), m.link(cs) if cs else 0, size))
        if R.random() < .4: es += [m.entry(b"%08d   " % i, 32, 0, 0) if R.random() < .999 else b"\xe5" + bytes(31) for i in range(-len(es) % slots)]      # full up to the last place
        need = max(1, -(-len(es) // slots)) + R.choice([0, 0, 0, 1, 2]) * (len(m.pool) > 60); cs = [c] + (m.take(need - 1) if need > 1 else []); m.link(cs); b = b"".join(es)
        for i, x in enumerate(cs): m.d[m.f.at(x):m.f.at(x) + m.per * 512] = b[i * m.per * 512:][:m.per * 512].ljust(m.per * 512, b"\0")
def harm(R, d):      # what a hostile program writes; often the disk is still sound afterwards
    f = Fat(d); w = lambda c, x: struct.pack_into("<I", d, f.table * 512 + 4 * c, x)
    if f.why: return "nothing"
    fs = list(f.where.items()); cs = list(f.used); e = R.choice(fs)[1] if fs else f.dirs[()][1][0]; k = int(os.environ.get("HARM", R.randrange(20))); folders = [a for _, a in fs if d[a + 11] & 16]; e = R.choice(folders) if k == 15 and folders and R.random() < .5 else e; ds = R.choice(list(f.dirs.values()))[1]
    if k == 0: w(R.choice(cs), R.choice([0, 1, R.choice(cs), 0x0FFFFFF7, f.top, 0x0FFFFFFF]))
    elif k == 1: struct.pack_into("<H", d, e + 26, R.choice(cs))
    elif k == 2: struct.pack_into("<I", d, e + 28, R.choice([0, 1, 0xFFFFFFFF, 5000]))
    elif k == 3 and len(fs) > 1: a = R.choice(fs)[1]; e = R.choice(folders) if folders and R.random() < .5 else e; d[a:a + 11] = d[e:e + 11]; d[a + 11] = R.choice([d[a + 11], d[a + 11], d[a + 11] & ~8]); return "a name twice"
    elif k == 4:      # rubbish behind the end of a directory: it must not come to life
        long = [q for _, q in f.dirs.values() if len(q) > 16 and any(not d[a] for a in q[:-16])]
        if long and R.random() < .7:      # the end at the last place of a sector
            ds = R.choice(long)
            for i, a in enumerate(ds):
                if not d[a]:
                    if i % 16 == 15: break
                    d[a:a + 32] = b"%08d   " % (90000000 + i) + b"\x20" + bytes(20)
        z = [a for a in ds if not d[a]]
        if z:
            i = ds.index(z[0])
            for a in ds[i + 1:]: d[a:a + 32] = d[e:e + 32] if R.random() < .5 else b"RUBBISH TXT" + bytes([32]) + R.randbytes(20)
            f.hint = next(q for q, (_, l) in f.dirs.items() if l is ds or l == ds); return "rubbish behind the end", f.hint
    elif k == 5:
        for c in R.sample(range(2, f.top), min(20, f.top - 2)):
            if c not in f.used: w(c, R.choice([R.choice(cs), 0x0FFFFFFF, 0x0FFFFFF7, c]))
        return "lost chains into used clusters"
    elif k == 6:
        for c in range(2, f.top): w(c, f.next(c) | R.choice([0, 0xF0000000, 0x50000000]))
        return "high bits in the table"
    elif k == 7 and f.copies == 2: d[(f.table + f.long) * 512:(f.table + 2 * f.long) * 512] = R.randbytes(f.long * 512); return "a second table of rubbish"
    elif k == 8: d[48:50] = struct.pack("<H", R.choice([0, 6, f.table, 65535, f.data])); return "FSInfo elsewhere"
    elif k == 9: d[1000:1008] = R.randbytes(8); return "a wrong count"
    elif k == 10: d[R.choice([13, 14, 16, 17, 22, 32, 36, 40, 41, 42, 44, 510])] ^= 1 << R.randrange(8)
    elif k == 11: d[e + 11] ^= R.choice([1, 2, 4, 8, 16])
    elif k == 12: d[e + R.randrange(32)] ^= 1 << R.randrange(8)
    elif k == 13: a = R.choice(ds); d[a:a + 32] = R.randbytes(32)
    elif k == 14: w(R.choice(list(f.dirs.values()))[0][-1], 0); return "a directory marked as free"
    elif k == 15 and len(fs) > 1: a = R.choice(fs)[1]; d[a + 20:a + 22], d[a + 26:a + 32] = d[e + 20:e + 22], d[e + 26:e + 32]; d[a + 11] = d[e + 11]; return "two entries, one file"
    elif k == 16:
        for a, b in zip(ds, ds[1:]):
            if d[a] and d[b] and d[b + 11] != 15 and d[b:b + 11] not in DOTS and d[a:a + 11] not in DOTS:
                f.hint = next(q for q, (_, l) in f.dirs.items() if l is ds or l == ds); d[b] = 0xE5; d[a:a + 32] = b"\x41" + b"q\0" * 5 + bytes([15, 0, checksum(raw("NEW.TXT"))]) + b"q\0" * 6 + b"\0\0" + b"q\0" * 2; return "a long name waits", f.hint
    elif k == 17:
        for c in R.sample(range(2, f.top), max(0, f.top - 2 - R.randrange(8))):
            if c not in f.used and not f.next(c): w(c, 0x0FFFFFFF)
        return "hardly a free cluster"
    elif k == 18: a = R.choice(range(f.table * 512, f.data * 512)); d[a] ^= 1 << R.randrange(8)
    else: d[e:e + 11] = R.choice([DOTS[0], DOTS[1], b"\xe5" * 11, b" " * 11, b"a       txt", b"\0" * 11])
    return "one thing"
def expected(f, op, p, data, q):      # the answer, and whether the directory must grow
    if op == "write" and len(data) > 900000: return "tooLong", 0
    if op == "rename" and p[:-1] != q[:-1]: return "illegal", 0
    if f.why: return "damaged", 0
    if any(map(ODD, p)) or op == "rename" and ODD(q[-1]): return "illegal", 0
    for i in range(1, len(p)):
        if p[:i] in f.twice: return "twice", 0
        if p[:i] not in f.dirs or f.tree.get(p[:i], 0) is not None: return "illegal", 0
    if p in f.twice: return "twice", 0
    there = p in f.tree; folder = there and f.tree[p] is None; k = -(-len(data) // (f.per * 512)) if op == "write" else 1
    if op == "rename": return "illegal" if not there or p == q else "twice" if q in f.twice else "illegal" if q in f.tree else "ok", 0
    if op == "rmdir": return "illegal" if not folder or f.inside[p] else "ok", 0
    if op == "delete": return "illegal" if not there or folder else "ok", 0
    if op == "append":
        if folder or not there and data: return "illegal", 0
        if not there: return expected(f, "write", p, data, q)      # nothing behind a file that is not there: an empty file
        z = len(f.tree[p]); size = f.per * 512
        if z + len(data) > 900000: return "tooLong", 0
        k = -(-(z + len(data)) // size); return "ok" if k == -(-z // size) or k <= f.free() else "full", 0
    if there: return ("illegal", 0) if op == "mkdir" or folder else ("ok" if k <= f.free() else "full", 0)
    places = f.dirs[p[:-1]][1]; grow = all(f.d[a] not in (0, 0xE5) for a in places)
    return "ok" if k + grow <= f.free() else "full", grow
def fsck(path, ok):
    r = subprocess.run(["fsck.fat", "-n", path], capture_output=True, text=True); l = [x.strip() for x in r.stdout.splitlines()[1:]]
    bad = [x for x in l if x and not re.match(r"Reclaimed \d+ unused cluster|Leaving filesystem unchanged|Free cluster summary uninitialized|.*\d+ files, \d+/\d+ clusters" + ("" if ok else r"|FATs differ but appear|Using first FAT|Wrong checksum for long file name|\(Short name .* may have changed|Not auto-correcting this|Orphaned long file name part|Auto-deleting|Long filename fragment .* found outside a LFN sequence|\(Maybe the start bit is missing"), x)]
    assert not bad, bad; assert ok < 2 or r.returncode == 0, l
def after(op, t, p, data, q):      # the new tree
    if op in ("write", "mkdir"): return {**t, p: data if op == "write" else None}
    if op == "append": return {**t, p: t.get(p, b"") + data}
    if op == "rename": return {q + a[len(p):] if a[:len(p)] == p else a: b for a, b in t.items()}
    return {a: b for a, b in t.items() if a != p}
def front(f, p):      # the pieces of the long name in front of an entry
    q = f.dirs[p[:-1]][1]; i = q.index(f.where[p]); l = []
    while i > 0 and len(l) < 20 and f.d[q[i - 1]] != 0xE5 and f.d[q[i - 1] + 11] & 63 == 15 and f.d[q[i - 1] + 13] == checksum(p[-1]): i -= 1; l.append(q[i])
    return l
def session(server, other, proc, seed, T, say):
    R = random.Random(seed); hostile = seed % 3 != 0; img, dat, out = T + "/i", T + "/d", T + "/o"; d = Make(R, hostile).d; f = Fat(d); assert not f.why, f.why; clean = whole = True; open(img, "wb").write(d); hostile or fsck(img, 1)
    if hostile and R.random() < .03: d = base(1, 256, 3); clean = False; say["three tables"] += 1
    def ask(*a): server.stdin.write(" ".join(a) + "\n"); server.stdin.flush(); r = server.stdout.readline().strip(); assert r, "the server stopped"; return r
    for turn in range(R.choice([1, 2, 3])):
        hint = None
        if hostile:
            for _ in range(R.choice([1, 1, 2])): h = harm(R, d); hint = h[1] if isinstance(h, tuple) else hint; say["harm: " + (h if isinstance(h, str) else h[0])] += 1
            clean = False
        f = Fat(d); files = [p for p in f.tree if p] if not f.why else []; twins = sorted(f.twice) if not f.why else []; dirs = list(f.dirs) if not f.why else [()]
        p = R.choice(files) if files and R.random() < .5 else R.choice(dirs) + (raw(R.choice(["NEW.TXT", name(R)])),); p = R.choice(twins) + (() if R.random() < .5 else (raw("NEW.TXT"),)) if twins and R.random() < .8 else p; p = hint + (raw("NEW.TXT"),) if hint in dirs else p; p = p if R.random() < .95 else p + (raw("X"),); op = R.choice(OPS); kind = {"rmdir": None, "delete": b"", "append": b""}
        if op in kind and R.random() < .8: p = R.choice([a for a in files if type(f.tree[a]) is type(kind[op]) and (op != "rmdir" or not f.inside[a] or R.random() < .1)] or [p])
        if op == "rename" and files and R.random() < .8: p = R.choice(files)
        if R.random() < .08: k = R.randrange(11); p = p[:-1] + (p[-1][:k] + bytes([R.choice(b"\"*+,./:;<=>?[\\]|" + b"az {`~!\x7f\x80\0)-9@Z^#")]) + p[-1][k + 1:],)
        q = p[:-1] + (R.choice([raw("NEW.TXT"), raw(name(R)), R.choice(files or [p])[-1], R.choice(twins or [p])[-1], p[-1]]),); q = q if R.random() < .97 else q + q; q = q if R.random() < .9 else R.choice([a for a in dirs if len(a) == len(q) - 1] or [q[:-1]]) + q[-1:]; q = q if R.random() < .97 else q[:-1] + (b"A.B     TXT",)
        data = R.randbytes(R.choice([0, 1, 512, 513, 4096, R.randrange(3000), R.randrange(20000)]))
        if op == "append" and R.random() < .3: data = b""; p = p if R.random() < .3 else R.choice(dirs) + (raw(R.choice(["NEW.TXT", name(R)])),)      # so `touch` makes a file
        if proc and data: data = data.replace(b"\0", b"0")[:-1] + b"\n"      # it is typed: one long word
        source = R.choice([a for a in files if f.tree[a] is not None and not any(map(ODD, a)) and b"/" not in b"".join(a)] or [None]) if proc and op == "write" and R.random() < .5 else None
        if source: data = f.tree[source]
        open(img, "wb").write(d); open(dat, "wb").write(data); before = bytes(d)
        words = [op, img, typed(p), dat if op in ("write", "append") else typed(q) if op == "rename" else "-"]; got = ask(*words, out)
        if other:
            other.stdin.write(" ".join(words) + f" {out}2\n"); other.stdin.flush(); r = other.stdout.readline().strip(); assert r == got, ("nano says", r, "Lean says", got, typed(p)); say["same in nano"] += 1
            assert got != "ok" or open(out, "rb").read() == open(out + "2", "rb").read(), "nano gives other orders"
        if proc and not any("=" in w for w in words[2:]):
            def run(*l): proc.stdin.write(" ".join(l) + "\n"); proc.stdin.flush(); return proc.stdout.readline().strip()
            r = run(*(["cp", img, typed(source), typed(p)] if source else words), out + "3"); assert r == got, ("the process says", r, "Lean says", got, words, source); say["same in the process"] += 1; say["cp"] += source is not None
            assert got != "ok" or open(out, "rb").read() == open(out + "3", "rb").read(), "the process gives other orders"
            k = R.choice([1, 2, R.randrange(3, 40), -1, -2, -3, -4, -R.randrange(5, 12), -R.randrange(12, 50)]); r = run(*(["cp", img, typed(source), typed(p)] if source else words), out + "4", str(k)); x = open(out + "4", "rb").read()      # the k-th request for the disk fails (-k: the k-th write or flush), and all later ones
            assert (r == got if r not in ("noflush", "error", "unsure") else got == "ok" and open(out, "rb").read().startswith(x) if r == "unsure" else not x), ("an error of the disk", k, r); say["an error of the disk: " + (r if r in ("noflush", "error", "unsure") else "too late")] += 1
            if R.random() < .3:      # touch: append nothing
                open(dat + "0", "wb").close(); r = ask("append", img, typed(p), dat + "0", out + "5")
                y = run("touch", img, typed(p), "-", out + "6"); assert y == r and (y != "ok" or open(out + "5", "rb").read() == open(out + "6", "rb").read()), ("touch", y, "Lean says", r); say["touch " + r + (" new" if r == "ok" and p not in f.tree else "")] += 1
            for a in [] if f.why else R.sample(sorted(f.twice), min(2, len(f.twice))):
                if not any(map(ODD, a)) and b"/" not in b"".join(a): r = run("cat", img, typed(a), "-", out + "3"); assert r == "nothing", ("cat of a name that stands twice", r); say["cat refuses two"] += 1
            if source: r = run("cat", img, typed(source), "-", out + "3"); assert r == "tooLong" if len(data) > 900000 else r == "ok" and open(out + "3", "rb").read() == data, ("cat", r)
        want, grow = expected(f, op, p, data, q); assert open(img, "rb").read() == before; assert got == want, (op, got, want, f.why, typed(p)); say[op + " " + got] += 1
        if got != "ok": continue
        if op == "write" and p not in f.tree: say["new"] += 1
        if op == "append" and p not in f.tree: say["append makes a file"] += 1
        if grow: say["grown"] += 1
        o = open(out, "rb").read(); groups = [[]]; i = 0
        while i < len(o):
            if o[i]: groups[-1].append((int.from_bytes(o[i + 1:i + 5], "little"), o[i + 5:i + 517])); i += 517
            else: groups.append([]); i += 1
        assert groups.pop() == [] and len(o) == i; info = f.u(48, 2); info = info if info < f.table and before[512 * info:][:4] == b"RRaA" and before[512 * info + 484:][:4] == b"rrAa" and before[512 * info + 508:][:4] == b"\0\0\x55\xAA" else 0
        for s, b in sum(groups, []): assert (f.table <= s < f.total or s == info > 0) and len(b) == 512
        if (other or proc) and os.environ.get("ONLY"):
            for s, b in sum(groups, []): d[512 * s:512 * s + 512] = b
            continue
        new = after(op, f.tree, p, data, q); gone = front(f, p) if op in ("delete", "rename", "rmdir") else []; say["pieces deleted"] += len(gone); z = q if op == "rename" else p; states = 0; hold = R.randrange(1 << 30); at = R.random(); keep = None
        own = f.where.get(p); cells = {a: before[a:a + 32] for _, places in f.dirs.values() for a in places}
        def judge(x, last):      # one state of the disk after a stop
            nonlocal states; states += 1; g = Fat(x); assert not g.why, ("not sound", g.why); t = "new" if g.tree == new else "old" if g.tree == f.tree else None; assert t, ("neither", {typed(q) for q in g.tree.keys() | new.keys() if g.tree.get(q, 0) != new.get(q, 0)})
            if last: assert t == "new" or new == f.tree
            e = g.where.get(z); changed = [a for a, c in cells.items() if x[a:a + 32] != c]
            for a in changed:
                if a in gone or a == own and op in ("delete", "rmdir"): assert x[a] == 0xE5 and x[a + 1:a + 32] == cells[a][1:], "a deleted entry"; continue
                if op == "rename" and a == own: assert x[a:a + 11] == q[-1] and x[a + 11:a + 32] == cells[a][11:], "a renamed entry"; continue
                if op in ("write", "append", "mkdir") and a == e: assert a != own or x[a:a + 20] + x[a + 22:a + 26] == cells[a][:20] + cells[a][22:26]; continue
                i, places = next((l.index(a), l) for _, l in f.dirs.values() if a in l); end = next((j for j, b in enumerate(places) if not cells[b][0]), len(places)); assert i == end + 1 and x[a] == 0 and x[a + 1:a + 32] == cells[a][1:], "another entry was changed"
            if last: assert all(x[a] == 0xE5 for a in gone), "a long name is left"
            if clean and (last or R.random() < .15): open(img, "wb").write(x); fsck(img, 2 if last and whole else 0); say["fsck"] += 1
            if last or R.random() < .1:
                open(img, "wb").write(x); show = [p, z] + R.sample([q for q in g.tree if q], min(3, len(g.tree) - 1)); 
                def mark(q):
                    if q not in g.tree: return "-"
                    b = g.tree[q]
                    if b is None: return "d"
                    h = 7
                    for c in b: h = (h * 31 + c) % 1000003
                    return f"{len(b)}:{h}"
                r = ask("look", img, *map(typed, show)); assert r.split() == ["sound", *map(mark, show)], ("the reader of the specification", r); say["look"] += 1
            if clean and last:
                folder = new.get(z, b"") is None; r = subprocess.run(["mdir" if folder else "mtype", "-i", img, "::" + typed(z)], capture_output=True, env=os.environ | {"MTOOLS_SKIP_CHECK": "1"}); say["mtools"] += 1
                assert (r.returncode == 0) == (z in new) and (folder or z not in new or r.stdout == new[z]), r
            return t
        x = bytearray(before); seen = [judge(x, False)]
        for n, g in enumerate(groups):
            assert g and len({s for s, _ in g}) == len(g); start = bytes(x); subsets = [R.sample(g, R.randrange(len(g) + 1)) for _ in range(6)] + [[w] for w in R.sample(g, min(2, len(g)))] + [[v for v in g if v != w] for w in R.sample(g, min(3, len(g)))]
            for sub in subsets:
                y = bytearray(start)
                for s, b in sub: y[512 * s:512 * s + 512] = b
                judge(y, False)
                if R.random() < .1: keep = y      # the power may go here, and somebody goes on from it
            for i, (s, b) in enumerate(g):
                x[512 * s:512 * s + 512] = b; end = n == len(groups) - 1 and i == len(g) - 1; seen.append(judge(x, end))
        assert seen == sorted(seen, reverse=True), "back to the old tree"; say["states"] += states; g = Fat(x)
        assert all(x[a + 3] & 0xF0 == before[a + 3] & 0xF0 for a in range(f.table * 512, f.table * 512 + 4 * f.top, 4)), "the high bits of the table"
        if own is None and op == "write":      # a new entry: a plain file, and no long name that waited there, if there was another place
            a = g.where[p]; q = g.dirs[p[:-1]][1]; old = f.dirs[p[:-1]][1]; fits = lambda q, i, d: i and d[q[i - 1]] != 0xE5 and d[q[i - 1] + 11] & 63 == 15 and d[q[i - 1] + 13] == checksum(p[-1])
            assert x[a + 11] == 32 and x[a + 12:a + 20] == b"\0\0\0\0\x21\0\x21\0"
            if fits(q, q.index(a), x): say["took a long name"] += 1; stop = next((i for i, b in enumerate(old) if not before[b]), len(old) - 1); assert not any(before[b] in (0, 0xE5) and not fits(old, i, before) for i, b in enumerate(old[:stop + 1])), "a long name that waited"
        d = x
        if keep and at < .4: d = keep; whole = False; say["went on from a stop"] += 1
def work(a):
    path, seeds = a; server = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True); say = collections.Counter(); bad = []; two = os.environ.get("NANO"); other, proc = (subprocess.Popen(c.split(), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) if c else None for c in (two, os.environ.get("PROC")))
    with tempfile.TemporaryDirectory(dir="/dev/shm" if os.path.isdir("/dev/shm") else None) as T:
        for s in seeds:
            try: session(server, other, proc, s, T, say)
            except AssertionError as e: bad.append((s, str(e)[:400])); break
    server.stdin.close(); server.wait()
    for c in other, proc:
        if c: c.stdin.close(); assert c.wait() == 0 or bad
    return say, bad
def edges(path):      # the largest file, the longest directory: 65536 places, and the most clusters
    with tempfile.TemporaryDirectory() as T:
        R = random.Random(1)
        def run(d, k):
            open(T + "/i", "wb").write(d); open(T + "/d", "wb").write(R.randbytes(k)); a = set()
            for p in [[path]] + ([os.environ["NANO"].split()] if "NANO" in os.environ else []): r = subprocess.run(p, input=f"write {T}/i NEW.TXT {T}/d {T}/o\n", capture_output=True, text=True); assert r.returncode == 0, r.stderr; a.add((r.stdout.strip(), open(T + "/o", "rb").read() if r.stdout == "ok\n" else b""))
            assert len(a) == 1, "nano gives other orders"; return a.pop()[0]
        def wide(top): d = base(1, 34000); u = Fat(d); d[32:36] = struct.pack("<I", u.data + top - 2); assert Fat(d).top == top; return d
        def full(n, last):      # a root of n clusters without an end
            d = base(8, 4096); f = Fat(d); cs = [2, *range(4, n + 3)]
            for c, x in zip(cs, cs[1:] + [0x0FFFFFFF]):
                for k in range(2): struct.pack_into("<I", d, (f.table + k * f.long) * 512 + 4 * c, x)
            for i in range(n * 128): a = f.at(cs[i // 128]) + i % 128 * 32; d[a:a + 32] = b"%08d   \x20" % i + bytes(20)
            d[a:a + 1] = last; assert not Fat(d).why; return d
        if "PROC" in os.environ:      # a disk that does not say when a block is written: nothing is written there
            open(T + "/i", "wb").write(base(1, 1024)); open(T + "/d", "wb").write(b"x\n"); r = subprocess.run(os.environ["PROC"].split(), input="".join(f"{o} {T}/i A {a} {T}/o{i}\n" for i, (o, a) in enumerate([("write", T + "/d"), ("append", T + "/d"), ("delete", "-"), ("rename", "B"), ("mkdir", "-"), ("rmdir", "-")])), capture_output=True, text=True, env=os.environ | {"NOFLUSH": "1"})
            assert r.stdout == "noflush\n" * 6 and not any(os.path.getsize(f"{T}/o{i}") for i in range(6)), ("a disk without flush", r)
            # lines that mean nothing: nothing is changed. `K` followed by 256 names was once taken for K, because their number was one byte
            d = base(1, 1024); f = Fat(d); d[f.at(2):f.at(2) + 32] = b"K          \x20" + bytes(20); open(T + "/i", "wb").write(d); long = lambda n: "K" + "/A" * n
            odd = [(f"{o} {T}/i {p} {a}", w) for o in ("delete", "rmdir", "mkdir", "touch", "cat", "ls") for p, a, w in (("K", "B", "many"), (long(255), "-", "deep"), (long(256), "-", "deep"), ("2:K", "-", "illegal"), ("!", "-", "missing" if o != "ls" else "ok"))] + [(f"{o} {T}/i {p} {a}", w) for o in ("rename", "cp") for p, a, w in (("K", "!", "missing"), ("K", long(256), "deep"), (long(256), "K", "deep"), ("!", "!", "missing"))]
            r = subprocess.run(os.environ["PROC"].split(), input="".join(f"{l} {T}/o{i}\n" for i, (l, _) in enumerate(odd)), capture_output=True, text=True); assert r.returncode == 0 and r.stdout.split() == [w for _, w in odd] and not any(os.path.getsize(f"{T}/o{i}") for i, (l, w) in enumerate(odd) if w != "ok"), ("lines that mean nothing", [(a[0][:90], a[1], b) for a, b in zip(odd, r.stdout.split()) if a[1] != b], r.stderr[-300:])
            open(T + "/i", "wb").write(base(1, 1024))
            # each request for the disk fails once, in each operation; the host knows the right answer
            def lay(op, name, data):
                open(T + "/d", "wb").write(data); r = subprocess.run([path], input=f"{op} {T}/i {name} {T}/d {T}/o\n", capture_output=True, text=True); assert r.stdout == "ok\n", r; o = open(T + "/o", "rb").read(); x = bytearray(open(T + "/i", "rb").read()); i = 0
                while i < len(o):
                    if o[i]: s = int.from_bytes(o[i + 1:i + 5], "little"); x[512 * s:512 * s + 512] = o[i + 5:i + 517]; i += 517
                    else: i += 1
                open(T + "/i", "wb").write(x)
            lay("write", "OLD", b"a" * 2999 + b"\n"); lay("mkdir", "E", b""); open(T + "/d", "wb").write(b"b" * 1499 + b"\n")
            for op, p, a in ("write", "OLD", T + "/d"), ("append", "OLD", T + "/d"), ("delete", "OLD", "-"), ("rename", "OLD", "B"), ("mkdir", "F", "-"), ("rmdir", "E", "-"), ("cp", "OLD", "C"), ("touch", "OLD", "-"), ("touch", "NEW", "-"):
                r = subprocess.run(os.environ["PROC"].split(), input="".join(f"{op} {T}/i {p} {a} {T}/o {k}\n" for k in range(1, 121)), capture_output=True, text=True); l = r.stdout.split(); assert r.returncode == 0 and len(l) == 120, ("an error of the disk", op, r.stderr[-300:])
                n = l.index("ok"); assert 6 < n < 120 and set(l[n:]) == {"ok"} and set(l[:n]) == {"noflush", "error", "unsure"} and l[n - 1] == "unsure", (op, l)
        d = base(8, 4096); got = [run(d, 900000), run(d, 900001), run(full(512, b"9"), 1), run(full(512, b"\xe5"), 1), run(full(511, b"9"), 1), run(wide(65536), 900000), run(wide(65537), 1)]; assert got == ["ok", "tooLong", "crowded", "ok", "ok", "ok", "tooLong"], got
if __name__ == "__main__":
    edges(os.path.abspath(sys.argv[1])); n = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1; path = os.path.abspath(sys.argv[1]); say = collections.Counter(); bad = []
    with ProcessPoolExecutor(int(os.environ.get("JOBS", 4))) as x:
        for s, b in x.map(work, [(path, range(seed + i, seed + n, int(os.environ.get("PARTS", 16)))) for i in range(int(os.environ.get("PARTS", 16)))]):
            say += s; bad += b
            if bad: x.shutdown(wait=False, cancel_futures=True); break      # one failure is enough
    print(", ".join(f"{k} {v}" for k, v in sorted(say.items())))
    for b in bad[:4]: print("FAIL seed %d: %s" % b)
    sys.exit(1 if bad else print(n, "sessions ok"))
