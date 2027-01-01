#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""run.py OUT: are the driver contracts true of real runs in QEMU? OUT must not exist; it is left
there (about 2 GB). First: lake -f lakefile-link.toml build check. TEST, not proof.
Ordinary runs, disk errors, the last block, a print of 512 bytes; then planted drivers, each of
which must fail in the named line."""
import os, subprocess, sys

H = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(sys.argv[1]); os.mkdir(OUT)
GUESTS = {"guest": H + "/../leanbox/guest.S", "edges": H + "/edges.S"}

def run(case, guest, env={}, sed=""):
    w = f"{OUT}/{case}"
    subprocess.run([H + "/build.sh", w, GUESTS[guest], sed], check=True)
    subprocess.run([sys.executable, "-I", H + "/dump.py", w, "d"], check=True, env=os.environ | env)
    r = subprocess.run([sys.executable, "-I", H + "/check.py", w, "d"], capture_output=True, text=True)
    return r.returncode, r.stdout

edges = {"NBLOCKS": "6"}
for case, guest, env, must in [
        ("ordinary", "guest", {}, []),
        ("edges", "edges", edges, ["write block 5 -> a0 = 0", "read block 5 -> a0 = 0", "putn 512 bytes"]),
        ("read-error", "edges", edges | {"DISKERR": "read"}, ["read block 5 -> a0 = 1"]),
        ("write-error", "edges", edges | {"DISKERR": "write"}, ["write block 5 -> a0 = 1"])]:
    code, out = run(case, guest, env)
    print(f"== {case}\n{out}", end="")
    assert code == 0, f"{case}: a line is false"
    assert "system: that of KernelImage.lean" in out, f"{case}: not the system of the theorems"
    for m in must:
        assert m in out, f"{case}: no call '{m}'"

for case, sed, line in [
        ("wrong-register", r"s/^3:  fence iorw, iorw$/3:  li s1, 7\n    fence iorw, iorw/", "ret saved"),
        ("byte-beside", r"s/^    lbu a0, 0(t1)$/    lbu a0, 0(t1)\n    la t1, blockbuf\n    li t2, 90\n    sb t2, 512(t1)/", "read mem"),
        ("wrong-block", r"s/^    sd a1, 8(t0)$/    addi a6, a1, -1\n    sd a6, 8(t0)/", "write: no other block"),
        ("short-print", r"s/^    li t0, UART$/    li t0, UART\n    addi a1, a1, -1/", "out: exactly a1 bytes"),
        ("wrong-size", r"s/^    or s11, t1, t2$/    or s11, t1, t2\n    addi s11, s11, 1/", "blocks: s11")]:
    code, out = run(case, "guest", sed=sed)
    bad = [l for l in out.splitlines() if l.startswith("FAIL")]
    assert code != 0 and any(line in l for l in bad), f"{case}: '{line}' not refused\n{out}"
    print(f"ok   {case} refused: {bad[0]}")
print("PASS")
