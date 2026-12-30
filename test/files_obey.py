#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""files_obey.py OUT CHECKED NANO [COMMANDS]: is `Obey` true of the running machine while commands on files run? sandbox/obey.py, which stops QEMU before each record and compares all of the memory of `sys` and all blocks, with the programs of files/process/build.sh and a small FAT32 workspace in partition 3; no read fails here. At the end the workspace must be, bit for bit, what the orders of files/Change.lean make of it. Only disk images. After sandbox/build.sh and what files_box.py needs; many minutes, needs numpy and 2.5 GiB in /dev/shm. UNPROVEN test glue."""
import os, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); O, C, N = sys.argv[1:4]; COUNT = int(sys.argv[4]) if len(sys.argv) > 4 else 99
sys.argv[1:] = [O, C]; sys.path.insert(0, H); import files_box as box      # it reads its arguments when it is loaded
sys.argv[1:] = [O, N]; import obey
A = b"first\n" * 200
OPS = [("save NEW.TXT some words", "write", "NEW.TXT", b"some words\n"), ("cp A.TXT COPY.TXT", "write", "COPY.TXT", A), ("cp A.TXT A.TXT", "write", "A.TXT", A), ("add A.TXT more", "append", "A.TXT", b"more\n"), ("touch SUB/T.TXT", "append", "SUB/T.TXT", b""),
  ("mv A.TXT B.TXT", "rename", "A.TXT", "B.TXT"), ("mkdir SUB/DIR", "mkdir", "SUB/DIR", None), ("rmdir EMPTY", "rmdir", "EMPTY", None), ("rm COPY.TXT", "delete", "COPY.TXT", None)][:COUNT]
source = open(H + "/../sandbox/obey.py").read()
def change(a, b):
    global source; assert source.count(a) == 1, a; source = source.replace(a, b)
change("k == 15 and count[15] % 3 == 0", "False"); change("text = m.o.read(); ", "text = m.o.read(); at_end(img, text); ")
change('disk.make(img, f"{O}/sandbox.efi", {n.upper()', 'make(img, {n.upper()')
with tempfile.TemporaryDirectory() as T:
    want = first = box.workspace(T)
    for op in OPS: want = box.after(want, box.orders(want, op, T))
    def make(img, _): box.disk.make(img, O + "/sandbox.efi", {n: open(f"{O}/p/{n}", "rb").read() for n in "save add touch rm mv mkdir rmdir cp cat ls".split()}, ([(box.FIRST, box.COUNT)], [(box.FIRST, box.COUNT)])); box.put(img, first)
    def at_end(img, text):
        text = text.decode(errors="replace")
        assert "nothing changed" not in text and "stopped" not in text, text[-600:]; got = box.get(img); bad = [i for i in range(len(want) // 512) if got[512 * i:512 * i + 512] != want[512 * i:512 * i + 512]]; assert len(want) == len(first) and not bad, ("other blocks than Lean's orders", bad[:9])
        print("ok   the workspace is what files/Change.lean says, after", len(OPS), "commands,", sum(first[512 * i:512 * i + 512] != want[512 * i:512 * i + 512] for i in range(len(want) // 512)), "blocks changed")
    obey.LINE[:] = [box.HERE + op[0] for op in OPS]; obey.programs = dict; d = vars(obey); d.update(make=make, at_end=at_end); source = source[source.index("def main():"):source.index('LINES = [')]; exec(compile(source, "obey.py", "exec"), d); d["main"]()
