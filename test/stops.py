#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""stops.py OUTDIR: does the base stop where `obey` (proofs/Base.lean) says that it stops, and nowhere else? Our `drive` never gives a record that is out of bounds (`goes_on`), so no other test can see these checks.
Here a small program stands in its place in the image and gives records made by hand: one that is just inside the bounds, then the black screen and a wait for a key, which must come; and one that is just outside, where the base must say STOP. Under Linux, after host.sh. UNPROVEN test glue."""
import os, struct, subprocess, sys, tempfile
O = os.path.abspath(sys.argv[1]); image = bytearray(open(O + "/w/image", "rb").read()); drive = open(O + "/w/drive.x86", "rb").read(); at = image.index(drive); assert image.count(drive) == 1
COLS, ROWS, SIZE = 60, 20, 0x2000000; HIGH, PITCH = ROWS, 4 * (COLS + 2 + ROWS % 3)      # firm.c: letters of one point
r = lambda k, a=0, b=0, c=0: struct.pack("<4I", a, b, c, k)
KEY = r(5); BLACK = r(6 + 256 * PITCH, 0x400000, 0, HIGH)      # nothing lies at 0x400000
def fake(records, says):      # a program: gives these bytes, and says that they are so many
    code = lambda n: b"\x48\x8d\x35" + struct.pack("<i", n) + b"\x4c\x89\xc7\xb9" + struct.pack("<I", len(records)) + b"\xf3\xa4\x48\xc7\xc6" + struct.pack("<I", says) + b"\x31\xff\x41\xff\xe7"      # lea rsi, records; mov rdi, r8; mov ecx, all; rep movsb; mov rsi, says; xor edi, edi; jmp r15
    return code(len(code(0)) - 7) + records
def run(d, records, says=None):      # True: it has come to the key; False: STOP
    p = fake(records, len(records) if says is None else says); assert len(p) <= len(drive); image[at:at + len(p)] = p; open(d + "/image", "wb").write(image)
    x = subprocess.run([O + "/host", d, d + "/disk", str(COLS), str(ROWS)], input=b"", capture_output=True, timeout=60); err = x.stderr.decode(errors="replace")
    assert (x.returncode, err) in ((0, ""), (3, "the base says STOP\n")), (x.returncode, err); return x.returncode == 0
# what, just inside, just outside
CASES = [("a record of a kind that is not there", r(2), r(7)), ("a copy over itself, forwards", r(1, 0x500000, 0x500010, 16), r(1, 0x500000, 0x50000F, 16)), ("a copy over itself, backwards", r(1, 0x500010, 0x500000, 16), r(1, 0x50000F, 0x500000, 16)),
    ("a copy from behind the memory", r(1, SIZE - 16, 0, 16), r(1, SIZE - 15, 0, 16)), ("a copy to behind the memory", r(1, 0x500000, SIZE - 16, 16), r(1, 0x500000, SIZE - 15, 16)), ("8 bytes behind the memory", r(2, SIZE - 8), r(2, SIZE - 7)),
    ("a program that is not there", r(3, 41), r(3, 42)), ("too long an input", r(3, 41, 1 << 20), r(3, 41, (1 << 20) + 1)), ("a disk that is not there", r(4, 0, 0, 512), r(4, 1, 0, 512)), ("too large a piece of a disk", r(4, 0, 0, 65536), r(4, 0, 0, 65536 + 512)),
    ("a line longer than the screen's", r(6 + 256 * PITCH, 0x400000, 0, 1), r(6 + 256 * (PITCH + 4), 0x400000, 0, 1)), ("a line below the screen", r(6 + 256 * 8, 0x400000, HIGH - 1, 1), r(6 + 256 * 8, 0x400000, HIGH, 1)), ("points from behind the memory", r(6 + 256 * 8, SIZE - 8, 0, 1), r(6 + 256 * 8, SIZE - 7, 0, 1))]
with tempfile.TemporaryDirectory() as d:
    open(d + "/disk", "wb").write(bytes(1 << 20))
    for what, good, bad in CASES:
        assert run(d, good + BLACK + KEY), (what, "it stops, but this one is inside"); assert not run(d, bad + BLACK + KEY), (what, "it does not stop")
    assert run(d, BLACK + KEY); assert not run(d, BLACK + KEY, 24), "a last record of 8 bytes: it does not stop"      # the other 8 bytes lie there, but the program did not give them
    assert not run(d, b""), "no records at all: it does not stop"
print(f"ok   {len(CASES) + 2} reasons to stop: just outside the base says STOP, just inside it goes on")
