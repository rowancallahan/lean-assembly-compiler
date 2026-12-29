#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""disks.py OUTDIR LEANDIR N [SEED]: sessions of several commands, with pipes and several files, on one to three disks at once, most of them damaged, some with sectors that cannot be read. What is at a path says the second reading, listing.py; what is on the screen after every key says the specification, run by Lean. UNPROVEN test glue."""
import itertools, os, random, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import listing as L
from fuzz import N, O, SEED, build, numbers, pictures, spec, truth
BASE = []; PLACES = ["", "many/", "sub/", "sub/deep/", "many/f2.txt", "MANY/F2.TXT", "f0.txt", "f1.a", "many/f3.c", "sub/deep/f0.txt", "x"]
def paths(disks):      # what is at a path, None: nothing. disks: (Disk, can its first sector be read?, bytes in a sector)
    vols = [(b, w) for b, r, z in disks if (w := "its first sector cannot be read" if not r else L.refused(b) if z == 512 or L.refused(b) == "no FAT32" else "its sectors are not 512 bytes long") != "no FAT32"]; alone = len(vols) == 1 and not vols[0][1]
    names = b"".join(b"%d:/ " % k + (b"not opened: " + w.encode() if w else b"%d MiB" % (int.from_bytes(b[32:36], "little") // 2048)) + b"\n" for k, (b, w) in enumerate(vols, 1))
    def look(p):
        k, q = (int(p[0]), p[2:]) if p[1:2] == ":" else (len(vols) == 1, p); return L.listing(vols[k - 1][0], q) if 0 < k <= len(vols) and not vols[k - 1][1] and q else None
    return lambda p: names if p in ("/", "//") and not alone else L.everything(None, p[:-1], look) if p[-2:] == "//" else look(p)
def one(i):      # the pictures, and the sessions of which one must give them
    R = random.Random(f"{SEED}/{i}"); n = R.choice([1, 1, 2, 3]); disks, args, broken, used = [], [], False, ["/"]
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        for j in range(n):
            b = bytearray(R.choice(BASE)); f = R.choice([L.attack, L.damage, None]); f and f(R, b); first, z, more = True, 512, ""; b = L.Disk(b); b.size = R.choice([34 << 20] * 4 + [30 << 20])
            with open(f"{d}/{j}", "wb") as h: h.write(b); h.truncate(b.size)
            if (x := R.random()) < .15: a = R.choice([0, 40, 1200, 1300]); more = f",512,{a},{a + R.choice([0, 3])}"; first = a > 0; broken |= first
            elif x < .2: more, z = ",4096,1,0", 4096
            disks.append((b, first, z)); args.append(f"{d}/{j}{more}")
        def p(): used.append(R.choice([""] * (n == 1) + ["1:/", "2:/", "/", "3:"]) + R.choice(PLACES) or "/"); return used[-1]
        find = "ls" if broken else "find"      # with a sector that cannot be read `find` leaves out some directories; which, only it knows
        c = [R.choice([lambda: "ls", lambda: find, lambda: "ls " + p(), lambda: f"{find} {p()}", lambda: f"{find} {p()} | tail -n 5", lambda: "cat " + p(), lambda: f"cat {p()} {p()}", lambda: f"cat {p()} {p()}", lambda: f"cat {p()} | sort -r | head -n 7", lambda: f"grep 1 {p()} | wc", lambda: "wc < " + p(),
            lambda: "tail -n 3 " + p(), lambda: "sort -u " + p(), lambda: "foo", lambda: "echo a  b", lambda: "cat ''"])() for _ in range(R.randrange(1, 4 if broken else 6))]
        k = ("\r".join(c) + "\r").encode(); cols, rows = R.choice([45, 80, 253]), R.choice([16, 40, 100]); got = pictures("+".join(args), cols, rows, k)
    at = paths(disks); fs = {y: b"x" * 900001 if t is L.BIG else t for x in used for y in {x, x.rstrip("/") + "/"} | ({x.rstrip("/") + "//"} if not broken else set()) if (t := at(y)) is not None}
    maybe = [x for x in fs if broken and x != "/" or broken and n == 1]      # each of these may be there, or not
    ways = [(cols, rows, {x: t for x, t in fs.items() if x not in gone}, k) for r in range(len(maybe) + 1) for gone in itertools.combinations(maybe, r)]; assert len(ways) <= 4096
    if not broken: truth(ways[0], got)
    return numbers(got), ways, c, broken
if __name__ == "__main__":
    build(); J = os.cpu_count()
    with tempfile.TemporaryDirectory() as d:
        for i in range(4): L.disk(random.Random(f"{SEED}/base{i}"), f"{d}/{i}"); BASE.append(open(f"{d}/{i}", "rb").read()[:4 << 20])      # the end is empty
    with ThreadPoolExecutor(J) as p: r = list(p.map(one, range(N))); q = [(i, w) for i, (_, ways, _, _) in enumerate(r) for w in ways]; says = list(p.map(lambda j: spec([w for _, w in q[j::J]]), range(J)))
    good = {i for j in range(J) for (i, _), s in zip(q[j::J], says[j]) if s == r[i][0]}; bad = [i for i in range(N) if i not in good]
    if bad: i = bad[0]; sys.exit(f"BAD  {len(bad)} of {N}, the first: {i}, {r[i][2]}, there: {r[i][1][0][2]}")
    print(f"ok   {N} sessions on damaged disks, {sum(len(x[0]) for x in r)} pictures: as the specification says of what the second reading finds; {sum(x[3] for x in r)} with a sector that cannot be read")
