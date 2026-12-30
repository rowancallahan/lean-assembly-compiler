#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""files_spec.py CHECKED: the definitions `Sound` and `tree` of spec/Files.lean on small disk images, ordinary and damaged by hand. CHECKED: the directory of check.sh. A test of the definitions, there is no library yet."""
import os, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); env = os.environ | {"LEAN_PATH": os.path.abspath(sys.argv[1])}; T = tempfile.mkdtemp()
def sh(*a, **k): r = subprocess.run(a, capture_output=True, text=True, **k); assert r.returncode == 0, (a, r.stdout, r.stderr); return r.stdout
base = T + "/base"; sh("mkfs.fat", "-F", "32", "-s", "1", "-C", base, "34816")
for n, k in ("A.TXT", 1500), ("B.TXT", 600): open(T + "/" + n, "wb").write(b"a" * k); sh("mcopy", "-i", base, T + "/" + n, "::" + n)
sh("mmd", "-i", base, "::SUB"); sh("mcopy", "-i", base, T + "/A.TXT", "::SUB/C.TXT")
b = open(base, "rb").read(); u = lambda a, n: int.from_bytes(b[a:a + n], "little"); size = u(36, 4); data = 32 + 2 * size; root = data * 512
def table(d, c, x):
    for k in 0, 1: struct.pack_into("<I", d, (32 + k * size) * 512 + 4 * c, x)
def entry(name): i = b.index(name, root); assert i % 32 == 0; return i
A, B, SUB = entry(b"A       TXT"), entry(b"B       TXT"), entry(b"SUB     ")
first = lambda e: u(e + 26, 2); END = 0x0FFFFFFF; new = 60; four = ["A.TXT", "B.TXT", "SUB", "SUB/C.TXT"]
def point(d, e, c): struct.pack_into("<H", d, e + 26, c)
def double(d):      # a second, empty A.TXT in slot 8; the free slots before it become deleted ones
    for i in range(8):
        if d[root + 32 * i] == 0: d[root + 32 * i] = 0xE5
    assert not any(d[root + 256:root + 288]); d[root + 256:root + 267] = b"A       TXT"
cases = {      # what is changed, sound?, what is at the four paths (d: directory, f: file, -: nothing)
  "ordinary": (lambda d: None, True, "ffdf"),
  "a lost cluster": (lambda d: table(d, new, END), True, "ffdf"),
  "the directory longer by an empty cluster": (lambda d: (table(d, new, END), table(d, u(44, 4), new)), True, "ffdf"),
  "the free count wrong": (lambda d: d.__setitem__(slice(1000, 1004), b"\1\2\3\4"), True, "ffdf"),
  "two files share a cluster": (lambda d: point(d, B, first(A) + 1), False, "ffdf"),
  "a file in the cluster of a directory": (lambda d: point(d, B, first(SUB)), False, "f-df"),
  "a chain in a circle": (lambda d: table(d, first(A) + 2, first(A)), False, "-fdf"),
  "a chain longer than the size": (lambda d: (table(d, first(A) + 2, new), table(d, new, END)), False, "-fdf"),
  "a chain through a free cluster": (lambda d: table(d, first(A), 0), False, "-fdf"),
  "a directory in a cluster marked as free": (lambda d: table(d, first(SUB), 0), False, "ffdf"),
  "a directory that is its own root": (lambda d: point(d, SUB, u(44, 4)), False, "ffd-"),
  "a name twice": (double, True, "-fdf"),
  "an empty file with a cluster": (lambda d: struct.pack_into("<I", d, B + 28, 0), False, "ffdf"),
  "a cluster behind the end": (lambda d: point(d, B, 0xFFFF) or struct.pack_into("<H", d, B + 20, 0xFFF), False, "f-df"),
  "more sectors than the range": (lambda d: struct.pack_into("<I", d, 32, u(32, 4) + 1), False, "ffdf"),
  "255 tables": (lambda d: d.__setitem__(16, 255), False, None),
  "no mirror of the table": (lambda d: d.__setitem__(40, 0x81), False, "ffdf"),
}
def one(n):
    f, sound, want = cases[n]; d = bytearray(b); f(d); assert n == "ordinary" or d != b; p = f"{T}/{n.replace(' ', '_')}"; open(p, "wb").write(d)
    o = sh("lean", "--run", here + "/files_spec.lean", p, *four, env=env).splitlines(); os.unlink(p)
    got = "".join({"n": "-", "d": "d"}.get(l.split(": ")[1][0], "f") for l in o[1:]); assert len(got) in (0, 4)
    return n, o[0].split(" [")[0].split(" none")[0].split(" (some")[0], (o[0].startswith("sound") == sound) and (want is None or got == want), got
with ThreadPoolExecutor(4) as x: rs = list(x.map(one, cases))
for r in rs: print("ok  " if r[2] else "FAIL", *r[:2], r[3], sep="  ")
assert all(r[2] for r in rs); print(len(rs), "disks as expected")
