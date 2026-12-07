#!/usr/bin/env python3
"""Whole-image check of the PROPOSED Spec decoder (Testing/x86/Spec/X86/Kraken.lean) on code the translator emits:
walks IMAGE linearly with `x86Decode` (DecodeDump.lean, X86_IMG mode) and with `objdump -D`; every instruction must
decode, with objdump's length and objdump's reading. Not trusted; a test. Usage: image_check.py IMAGE.bin"""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
here = os.path.dirname(os.path.abspath(__file__)); main_dir = os.path.join(here, "..", "..", "..", "Main")
src = open(os.path.join(here, "objdump_check.py")).read()
ns = {}; exec(src.split("def main():")[0].replace("N = int(sys.argv[1]) if len(sys.argv) > 1 else 40", "N = 0"), ns)
canon = ns["objdump_canon"]
img = sys.argv[1]
od = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "-w", img],
                    capture_output=True, text=True, check=True).stdout
dis = []
for l in od.splitlines():
    m = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", l)
    if m: dis.append((int(m.group(1), 16), len(m.group(2).split()), canon(m.group(3))))
lean = subprocess.run(["lake", "-f", "lakefile-x86.toml", "--packages=lake-packages-x86.json", "env", "lean",
                       os.path.join(here, "DecodeDump.lean")], cwd=main_dir, capture_output=True, text=True,
                      env=dict(os.environ, X86_IMG=os.path.abspath(img)))
dec = [l for l in lean.stdout.splitlines() if l and not l.startswith(("warning", "info"))]
def tgt(x):
    m = re.fullmatch(r"(j\w+) (-?\d+)", x)
    return "%s %d" % (m.group(1), int(m.group(2)) % 2**64) if m else x
bad = 0
assert len(dec) == len(dis), (len(dec), len(dis), dec[-1:], lean.stderr[-1000:])
for (a, n, o), d in zip(dis, dec):
    pc, ln, form = d.split(" ", 2) if "UNDECODABLE" not in d else (d.split()[0], "0", "UNDECODABLE")
    if int(pc) != a or int(ln) != n or tgt(form) != tgt(o):
        bad += 1
        if bad <= 20: print("MISMATCH @%d objdump %d %s / decoder %s" % (a, n, o, d))
print("image_check: %s: %d instructions, %d mismatches" % (os.path.basename(img), len(dis), bad))
sys.exit(1 if bad else 0)
