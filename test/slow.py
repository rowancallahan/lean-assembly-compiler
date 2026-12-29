#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""slow.py OUTDIR: `find` on disks made to cost time: directories that contain themselves, and 400 directories that are all one loop of 1900 clusters. It must end within 10 seconds, and say what it left out. And its limits, 500000 bytes and 1000 directories: the answer must be the one of the second reading, listing.py, also where a line just fits. Under Linux, with host. UNPROVEN test glue."""
import os, subprocess, sys, tempfile, time
from listing import everything, listing, reads
O = os.path.abspath(sys.argv[1])
def disk(img, per, dirs, first, loop=0, files=0, one=b""):      # /L: `dirs` directories, which all begin at cluster `first`, 0: at /L itself; `loop` clusters from there on, full of deleted entries; or `files` files in that cluster, and a directory that cannot be typed. `one`: one more file in /L
    mib = max(34, 40 * per if per > 1 else 0); sh = lambda *c: subprocess.run(c, check=True); open(img, "wb").truncate(mib << 20)
    sh("mformat", "-F", "-c", str(per), "-T", str(mib * 2048), "-h", "16", "-s", "63", "-i", img, "::"); sh("mmd", "-i", img, "::/L")
    with open(img, "r+b") as f:
        b = f.read(512); n = lambda a, k: int.from_bytes(b[a:a + k], "little"); table = n(14, 2) * 512; data = table + b[16] * n(36, 4) * 512; size = per * 512
        def put(a, x): f.seek(a); f.write(x)
        es = b"".join((b"%d" % k).ljust(11) + b"\x10" + bytes(14) + (first or 3).to_bytes(2, "little") + bytes(4) for k in range(dirs)) + (one.ljust(11) + b" " + bytes(20) if one else b"") + bytes(32); k = -(-len(es) // size)
        for i in range(k): put(data + (1 + i) * size, es[i * size:(i + 1) * size].ljust(size, b"\0")); put(table + 4 * (3 + i), (4 + i if i + 1 < k else 0x0FFFFFFF).to_bytes(4, "little"))
        if files: put(data + (first - 2) * size, b"x".ljust(11) + b"\x10" + bytes(20) + b"".join((b"%d" % k).ljust(11) + b" " + bytes(16) + (k ** 4).to_bytes(4, "little") for k in range(files))); put(table + 4 * first, b"\xff\xff\xff\x0f")
        for c in range(first, first + loop): put(data + (c - 2) * size, b"\xe5" * size); put(table + 4 * c, (first if c + 1 == first + loop else c + 1).to_bytes(4, "little"))
def find(img, rest):
    t = time.time(); r = subprocess.run([O + "/host", O + "/w", img, "150", "60"], input=b"find L" + rest + b"\r", capture_output=True); t = time.time() - t; assert r.returncode == 0, r.stderr
    return t, [x[1] for x in reads(r.stdout[-2 * 60 * 152:], 150)[1:-1]]
def same(img, strict=False):      # the whole answer: its beginning, how much is not shown, its end
    b = open(img, "rb").read(16 << 20); want = everything(b, "L/", lambda p: listing(b, p)); t, l = find(img, b""); ls = want.splitlines(); n = len(l) - 1; rest = want[len(b"".join(x + b"\n" for x in ls[:n])):]
    assert l[:-1] == ls[:n] and l[-1] == b"%d more lines, %d bytes" % (len(ls) - n, len(rest)), (l[-3:], len(ls), len(want)); _, e = find(img, b" | tail -n 20"); assert e == ls[-20:], (e[-3:], ls[-3:]); return want
STOP = b"stopped here: more than 500000 bytes, or 1000 directories"
with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
    for name, a, says in (("in itself", (1, 1, 0), b" not looked into"), ("14 times in itself", (1, 14, 0), STOP), ("120 times in itself", (8, 120, 0), STOP), ("400 loops", (1, 400, 100, 1900), b" not looked into: cannot be opened, or takes too long")):
        disk(d + "/i", *a); t, l = find(d + "/i", b" | tail -n 1"); assert t < 10 and len(l) == 1 and l[0].endswith(says), (name, t, l); "loops" in name or same(d + "/i"); print(f"ok   {name}: {t:.1f} s, the last line: {l[0].decode()[-90:]}")
    full = 0
    for k in range(24):      # one name longer each time, until a line just fits: 500000 bytes and the last line
        disk(d + "/i", 8, 400, 100, files=120, one=b"A" * (k % 8 + 1) + (b"BCD"[:k // 8] if k > 7 else b"")); w = same(d + "/i"); assert w.endswith(STOP + b"\n"); full += len(w) == 500000 + len(STOP) + 1
    assert full; print(f"ok   the limits: 24 disks, on {full} a line just fits")
