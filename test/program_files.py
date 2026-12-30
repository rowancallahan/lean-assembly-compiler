#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""program_files.py OUT: broken program files on partition 1, in QEMU: each must be refused with the right sentence, and nothing may be written. `typed_starts` (proofs/Starts.lean) proves it of the Lean source; this looks at the machine. After nano/build.sh and sandbox/build.sh. Only disk images."""
import os, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); sys.path.insert(0, H + "/../sandbox"); import disk, texts
from machine import Machine
START = disk.P[0][0] * 512; echo = open(O + "/w/echo.x86", "rb").read(); assert len(echo) < 1 << 20
FILES = {"GOOD": echo, "MOST": echo.ljust(1 << 20, b"\0"), "BIG": echo.ljust((1 << 20) + 1, b"\0"), "EMPTY": b"", "CIRCLE": echo, "SHORT": echo, "LONG": echo, "SAVE": open(O + "/p/save", "rb").read(), "FREE": echo, "OUT": echo, "SELF": echo}
n = lambda b, a, k: int.from_bytes(b[a:a + k], "little")
def chain(b, name):      # the places of the entries of the table for this file, in both copies
    v = b[START:START + 512]; per, first, copies, size = v[13], n(v, 14, 2), v[16], n(v, 36, 4); data = first + copies * size; assert per == 1 and copies == 2
    root = START + (data + (n(v, 44, 4) - 2) * per) * 512; e = next(b[p:p + 32] for p in range(root, root + 512, 32) if b[p:p + 11] == name.ljust(11).encode()); c = n(e, 26, 2) + n(e, 20, 2) * 65536; l = []
    while c < 0x0FFFFFF8: l.append(c); c = n(b, START + first * 512 + 4 * c, 4) & 0x0FFFFFFF
    return l, lambda c, to: [b.__setitem__(slice(p := START + (first + k * size) * 512 + 4 * c, p + 4), to.to_bytes(4, "little")) for k in range(copies)]
def play(t, what, change, want, later=False, volume=False):      # `later`: the firmware could not start from such a disk, so it is damaged behind the first prompt
    img = f"{t}/{what}"; disk.make(img, O + "/sandbox.efi", FILES); volume and disk.volume(img, 3, H + "/../files/workspace.py"); b = bytearray(open(img, "rb").read()); later or change(b); open(img, "wb").write(b); m = Machine(img)
    try:
        m.until("\n$ ", 120)
        if later:
            change(b)
            with open(img, "r+b") as f: f.seek(START); f.write(b[START:START + 512])
        for name, says in want.items():
            got = m.do(f"{name.lower()} a b", 240); assert says(got), (what, name, got); print("ok  ", what, name, "|", got.strip(), flush=True)
    finally: m.stop()
    assert open(img, "rb").read() == b, "the disk was changed"
def chains(b):
    for name in "CIRCLE SHORT LONG FREE OUT SELF".split():
        l, put = chain(b, name); assert len(l) == -(-len(echo) // 512) >= 4, len(l)
        {"CIRCLE": lambda: put(l[-1], l[0]), "SHORT": lambda: put(l[2], 0x0FFFFFFF), "LONG": lambda: put(l[-1], chain(b, "GOOD")[0][0]), "FREE": lambda: put(l[2], 0), "OUT": lambda: put(l[2], 0x0FFFFFF0), "SELF": lambda: put(l[1], l[1])}[name]()
runs = lambda g: g == "a b\n"; no = lambda g: g == texts.T[4]; big = lambda g: g == texts.T[5]; empty = lambda g: g == texts.T[23]; size = lambda s: lambda b: b.__setitem__(slice(START + 32, START + 36), s.to_bytes(4, "little"))      # the volume says that it has s sectors
with tempfile.TemporaryDirectory() as t:
    play(t, "chains", chains, {"GOOD": runs, "MOST": runs, "BIG": big, "EMPTY": empty, "NOTHERE": no, "EFI": no, **{k: no for k in "CIRCLE SHORT LONG FREE OUT SELF".split()}, "GOOD ": runs})
    play(t, "first sector is zero", lambda b: b.__setitem__(slice(START, START + 512), bytes(512)), {"GOOD": no}, True)
    N = disk.P[0][1]
    play(t, "it says 2^31 sectors", size(1 << 31), {"GOOD": no, "NOTHERE": no}, True)
    play(t, "it says one sector more than the partition has", size(N + 1), {"GOOD": no}, True)
    play(t, "it says as many as the partition has", size(N), {"GOOD": runs}, True)
    a, n = disk.P[2]      # and the same with the partition of a command on files
    def workspace(more):
        def go(b): v = n + more; b[a * 512 + 32:a * 512 + 36] = v.to_bytes(4, "little")
        return go
    play(t, "a workspace that says one sector more than its partition has", workspace(1), {"R:3 W:3 SAVE": lambda g: "damaged" in g and "nothing" in g.lower()}, volume=True)
