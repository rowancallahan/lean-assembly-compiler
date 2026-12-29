#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""slow.py OUTDIR: `find` on disks made to cost time: directories that contain themselves, and 400 directories that are all one loop of 1900 clusters. It must end within 10 seconds, and say what it left out. And its limits, 500000 bytes and 1000 directories: the answer must be the one of the second reading, listing.py, also where a line just fits. And a directory and a file that are too big, and very many volumes: none may stop the machine. Under Linux, with host. UNPROVEN test glue."""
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
    t = time.time(); r = subprocess.run([O + "/host", O + "/w", img, "150", "60"], input=b"find L" + rest + b"\r", capture_output=True, timeout=60); t = time.time() - t; assert r.returncode == 0, r.stderr
    return t, [x[1] for x in reads(r.stdout[-2 * 60 * 152:], 150)[1:-1]]
def same(img, strict=False):      # the whole answer: its beginning, how much is not shown, its end
    b = open(img, "rb").read(16 << 20); want = everything(b, "L/", lambda p: listing(b, p)); t, l = find(img, b""); ls = want.splitlines(); n = len(l) - 1; rest = want[len(b"".join(x + b"\n" for x in ls[:n])):]
    assert l[:-1] == ls[:n] and l[-1] == b"%d more lines, %d bytes: Ctrl-F" % (len(ls) - n, len(rest)), (l[-3:], len(ls), len(want)); _, e = find(img, b" | tail -n 20"); assert e == ls[-20:], (e[-3:], ls[-3:]); return want
STOP = b"stopped here: more than 500000 bytes, or 1000 directories"
with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
    for name, a, says in (("in itself", (1, 1, 0), b" not looked into"), ("14 times in itself", (1, 14, 0), STOP), ("120 times in itself", (8, 120, 0), STOP), ("400 loops", (1, 400, 100, 1900), b" not looked into: cannot be opened, or takes too long")):
        disk(d + "/i", *a); t, l = find(d + "/i", b" | tail -n 1"); assert t < 10 and len(l) == 1 and l[0].endswith(says), (name, t, l); "loops" in name or same(d + "/i"); print(f"ok   {name}: {t:.1f} s, the last line: {l[0].decode()[-90:]}")
    full = 0
    for k in range(24):      # one name longer each time, until a line just fits: 500000 bytes and the last line
        disk(d + "/i", 8, 400, 100, files=120, one=b"A" * (k % 8 + 1) + (b"BCD"[:k // 8] if k > 7 else b"")); w = same(d + "/i"); assert w.endswith(STOP + b"\n"); full += len(w) == 500000 + len(STOP) + 1
    assert full; print(f"ok   the limits: 24 disks, on {full} a line just fits")
    def run(cmd, *disks, most=15, rows=60):
        t = time.time(); r = subprocess.run([O + "/host", O + "/w", "+".join(disks), "100", str(rows)], input=cmd + b"\r", capture_output=True, timeout=60); t = time.time() - t; assert r.returncode == 0 and t < most, (cmd, t, r.stderr); return [x[1] for x in reads(r.stdout[-2 * rows * 102:], 100)[1:-1]]
    lost = b": not there, there twice, damaged or slow; several disks: 1:/PATH"; disk(d + "/i", 1, 1, 100, 2100, one=b"OK")      # a directory of 2100 sectors: more than a program can be given
    for p in (b"L/0/", b"L/0/X", b"L/0/X/Y"): assert run(b"cat " + p, d + "/i") == [p + lost]
    assert run(b"cat L/OK", d + "/i") == []; print("ok   a directory of 2100 sectors: not opened, and its neighbour is")
    open(d + "/big", "wb").truncate(400 << 20); open(d + "/f", "wb").truncate(300 << 20); sh = lambda *c: subprocess.run(c, check=True); sh("mformat", "-F", "-c", "8", "-T", str(400 * 2048), "-h", "16", "-s", "63", "-i", d + "/big", "::"); sh("mcopy", "-i", d + "/big", d + "/f", "::/BIG.BIN")
    assert run(b"ls", d + "/big") == [b"314572800 BIG.BIN"] and run(b"cat BIG.BIN", d + "/big") == [b"BIG.BIN" + lost]; print("ok   a file of 300 MB: refused in time")
    b = bytearray(open(d + "/big", "rb").read(512)); vol = lambda name, k: (b.__setitem__(slice(32, 36), (2048 * k).to_bytes(4, "little")), open(d + "/" + name, "wb").write(b), os.truncate(d + "/" + name, k << 20), d + "/" + name)[3]
    for n in (1, 2, 8, 9, 10, 11, 20, 253, 254, 255, 256, 300):      # so many volumes; the last but one claims a sector too much, if there are two
        v = [vol(f"v{k}", k + 1) for k in range(n)]; says = [b"%d:/ %d MiB" % (k + 1, k + 1) for k in range(min(n, 254))]
        if n > 1: os.truncate(v[-2], (n - 1 << 20) - 512); says[n - 2:n - 1] = [b"%d:/ not opened: it claims more sectors than it has" % (n - 1)] if n < 256 else []
        if n > 254: says.append(b"more volumes, without a number")
        got = [run(b"ls | " + c, *v, rows=210) for c in (b"head -n 200", b"tail -n 200")]; assert got == ([[], []] if n == 1 else [says[:200], says[-200:]]), (n, got)
    for n in 9, 10, 11, 99, 100, 101, 254, 255:      # a number of one, two, three digits: the file on the last volume; the only one, so that it is not found on another
        v = [vol(f"v{k}", 1) for k in range(n - 1)] + [d + "/i"]; p = b"%d:/L/OK" % n
        for q in (p, b"0" + p, b"%d:/L/OK" % (n - 1), b"%d:/L/OK" % (n + 1), b"1" + b"0" * 3 + p[-6:], b":/L/OK", b"%d:L/OK" % n): assert run(b"cat " + q, *v) == ([] if q in (p, p.replace(b":/", b":")) and n < 255 else [q + lost]), (n, q)
    a = vol("a", 1); os.truncate(a, (1 << 20) - 512); assert run(b"ls", a) == [b"1:/ not opened: it claims more sectors than it has"] and run(b"cat x", a) == [b"x" + lost]
    for how, disks in (("another size, says the disk", [a]), ("another size, says the firmware", [vol("a", 1) + ",4096,1,0"])):
        if "disk" in how: b[12] = 4; vol("a", 1); b[12] = 2
        assert run(b"ls", *disks) == [b"1:/ not opened: its sectors are not 512 bytes long"], how
    assert run(b"cat 1:/L/OK", d + "/i", d + "/big") == [] and run(b"cat L/OK", d + "/i", d + "/big") == [b"L/OK" + lost]      # with two disks a path needs its number
    for n in (1, 2): disk(f"{d}/{n}", 1, 1, 100, files=30 * n, one=b"FILE%d" % n)      # nothing of one disk may be taken for the other's: the same places, other contents
    x = [everything(open(f"{d}/{n}", "rb").read(8 << 20), f"{n}:/L/", lambda p, n=n: listing(open(f"{d}/{n}", "rb").read(8 << 20), p[3:])).splitlines() for n in (1, 2)]; r = subprocess.run([O + "/host", O + "/w", f"{d}/1+{d}/2", "100", "200"], input=b"find 1:/L\rfind 2:/L\rfind 1:/L\r", capture_output=True, timeout=60); assert r.returncode == 0, r.stderr
    assert x[0] != x[1] and [l[1] for l in reads(r.stdout[-2 * 200 * 102:], 100) if l[0] == 4] == x[0] + x[1] + x[0]
    print("ok   the list: 1 to 300 volumes (254 have a number), and one that is not opened; a file on volume 9 to 254")
