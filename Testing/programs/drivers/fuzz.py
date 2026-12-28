#!/usr/bin/env python3
"""fuzz.py OUTDIR [N [NAME ..]]: the compiled programs of nano/ under Linux against models written separately in Python; random inputs, all cores. UNPROVEN test glue."""
import os, random, subprocess, sys
from screen_model import picture
O = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 400
def run(name, data):
    r = subprocess.run([f"{O}/{name}"], input=data, capture_output=True); assert r.returncode == 0, (name, r.returncode, r.stderr); return r.stdout
def screen(R, i):
    c, r = (255, 255) if i == 0 else (R.choice([1, 2, 5, 80, 160, 255]), R.choice([1, 2, 3, 25, 50])); font = R.randbytes(4096)
    text = b"\n" * 1000000 if i == 1 else bytes(R.choices([10, 65, 0, 255, 98], [R.choice([0, 1, 5]), 9, 1, 1, 9], k=R.choice([0, 1, c - 1, c, c + 1, 2 * c, 2 * c + 1, R.randrange(3000), c * r + R.randrange(-2, 3)]) % 99999))
    want = b"".join(int("".join(map(str, l)), 2).to_bytes(c, "big") for l in picture(c, r, font, text)); got = run("screen", bytes([c, r]) + font + text)
    assert got == want, f"{c} x {r}, text {text[:60]!r}: first difference at byte {next((k for k, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))}"
ALL = {"screen": screen}
def one(a):
    name, i = a
    try: ALL[name](random.Random(f"{name} {i}"), i)
    except AssertionError as e: return f"BAD {name}, case {i}: {e}"
def main():
    names = sys.argv[3:] or list(ALL); jobs = [(n, i) for n in names for i in range(N)]
    with __import__("multiprocessing").Pool() as p: bad = [r for r in p.imap_unordered(one, jobs, 8) if r]
    print("\n".join(bad[:5])); [print(f"{n}: {N} cases, {sum(b.startswith('BAD ' + n + ',') for b in bad)} bad") for n in names]; sys.exit(bool(bad))
if __name__ == "__main__": main()
