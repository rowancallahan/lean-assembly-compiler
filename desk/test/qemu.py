#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""qemu.py OUT CHK NANO KEYS [SEED]: the real thing: OUT/desk.efi in QEMU, random keys, now and then a pause; after each few keys the picture on the screen is compared, every pixel, with what the Lean text of `paint` gives for the state that the specification says. The time is not known beforehand: one of the last seconds must fit, and the clock must go on. Leaves a picture, OUT/qSEED.png. Needs fuzz.py's build (run that first). UNPROVEN test glue."""
import datetime, os, random, struct, subprocess, sys, time
O, C, N, n = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4]); seed = sys.argv[5] if len(sys.argv) > 5 else "1"; H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/..", N + "/Testing/programs/drivers"]; R = random.Random(seed)
from vm import VM, png
from see import disk
D = open(O + "/files", "rb").read(); W, Hi = 1280, 800; T = O + "/t"
count, table = struct.unpack_from("<I", D, 8)[0], struct.unpack_from("<I", D, 4)[0] - 512
ents = [struct.unpack_from("<5I", D, table + 20 * i) for i in range(count)]; info = [v for k, _, _, d, _ in ents for v in (k, struct.unpack_from("<I", D, d - 512)[0] if k == 3 else 0)]
CTRL = {9: ["tab"], 22: ["ctrl", "v"], 19: ["ctrl", "s"], 23: ["ctrl", "w"], 24: ["ctrl", "x"], 13: ["ret"], 32: ["spc"], 43: ["shift", "equal"], 45: ["minus"]}
def states(ks):
    line = " ".join(map(str, [count, W, Hi] + info + [v for k in ks for v in (0, k)])); return [bytes.fromhex(s) for s in subprocess.run([T + "/Answers"], input=line + "\n", capture_output=True, check=True, text=True).stdout.split()]
def picture(s, t, y, c):      # lines y .. y + c - 1, red green blue
    x = bytes(64) + struct.pack("<4I", W, Hi, W, 1) + bytes(16) + struct.pack("<II", y, c) + bytes(24) + t + s[16:] + bytes(512 - 288) + D
    p = subprocess.run([T + "/Texts"], input=b"\0" + struct.pack("<I", len(x)) + x, stdout=subprocess.PIPE, check=True).stdout[4:]; assert len(p) == 4 * W * c
    q = bytearray(3 * W * c); q[0::3], q[1::3], q[2::3] = p[2::4], p[1::4], p[0::4]; return bytes(q)
def full(s, t): return b"".join(picture(s, t, y, min(100, Hi - y)) for y in range(0, Hi, 100))
def times():
    now = datetime.datetime.now(datetime.timezone.utc)
    for back in range(6): d = now - datetime.timedelta(seconds=back); yield struct.pack("<H5B9x", d.year, d.month, d.day, d.hour, d.minute, d.second)
def main():
    ks = [R.choice([9, 9, 22, 22, 19, 19, 23, 24, 13, 13, 13] + [ord(c) for c in "jjjjk  bhll++-q"]) for _ in range(n)]; st = [bytes(32) + bytes([1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0]) + bytes(108)] + states(ks)
    img = f"{O}/q{seed}.img"; disk(img, O + "/desk.efi"); m = VM(O, ["-drive", f"format=raw,file={img}"]); i = seen = 0; ticks = set(); t0 = time.time()
    try:
        while True:
            t = time.time()
            while True:
                w, h, b = m.pixels(); ok = False
                if (w, h) == (W, Hi):
                    for u in [bytes(16), *times()] if not i else times():
                        g = full(st[i], u)
                        if g == b: ok = True; ticks.add(u); break
                if ok: break
                if time.time() - t > 25: png(f"{O}/bad{seed}.png", w, h, b); print(f"BAD  seed {seed}: after {i} keys {ks[:i]}: {O}/bad{seed}.png"); sys.exit(1)
            seen += 1
            if i == n: break
            k = min(R.randrange(1, 4), n - i)
            for c in ks[i:i + k]: m.key(CTRL.get(c) or [chr(c)])
            i += k
        png(f"{O}/q{seed}.png", w, h, b)
    finally: m.stop(); os.remove(img)
    assert len(ticks) > 1, "the clock stands still"
    print(f"ok   seed {seed}: {n} keys, {seen} pictures of {W} x {Hi}, each pixel as the Lean text says, {len(ticks)} different times [{time.time() - t0:.0f} s]")
if __name__ == "__main__": main()
