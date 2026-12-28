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
def keyboard(st, codes):      # a dictionary of what is held, instead of bits; the layout by rows
    rows = {2: ("1234567890-=", "!@#$%^&*()_+"), 16: ("qwertyuiop[]", "QWERTYUIOP{}"), 30: ("asdfghjkl;'`", 'ASDFGHJKL:"~'), 43: ("\\zxcvbnm,./", "|ZXCVBNM<>?"), 71: ("789-456+1230.",) * 2, 86: ("\\", "|"), 1: ("\x1b",) * 2, 14: ("\b\t",) * 2, 28: ("\r",) * 2, 55: ("*",) * 2, 57: (" ",) * 2}
    keys = {a + i: (x, y) for a, (p, q) in rows.items() for i, (x, y) in enumerate(zip(p, q))}
    held = {n for b, n in enumerate(["42", "54", "29", "e29", "caps", "58"]) if st >> b & 1}; pre = st >> 6; o = b""
    for c in codes:
        if pre >= 2: pre = (pre + 1) % 4; continue
        k = ("e" if pre else "") + str(c & 127)
        if not pre and c in (0xE0, 0xE1): pre = c - 0xDF; continue
        if k in ("42", "54", "29", "e29", "58"):
            if k == "58" and c < 128 and k not in held: held ^= {"caps"}
            held = held | {k} if c < 128 else held - {k}
        elif c < 128:
            x, y = {"e28": ("\r",) * 2, "e53": ("/",) * 2}.get(k) or (keys.get(c) if not pre else None) or ("", ""); up = bool(held & {"42", "54"})
            if x.isalpha(): x = chr(ord(x) - 96) if held & {"29", "e29"} else x.upper() if up != ("caps" in held) else x
            elif up: x = y
            o += x.encode()
        pre = 0
    return o + bytes([sum(1 << b for b, n in enumerate(["42", "54", "29", "e29", "caps", "58"]) if n in held) | pre << 6])
def keys(R, i):      # the first 256 cases: every state with a quarter of the codes, or with every code if ALL=1 (20 s); then long sequences
    if i < 256: cases = [bytes([i, c]) for c in range(0 if "ALL" in os.environ else i % 4, 256, 1 if "ALL" in os.environ else 4)]
    else: cases = [bytes([R.randrange(256)]) + bytes(R.choice([0xE0, 0xE1, 0x2A, 0xAA, 0x1D, 0x9D, 0x3A, 0xBA, R.randrange(256), R.randrange(128), R.randrange(128)]) for _ in range(R.randrange(3000)))]
    for x in cases: got, want = run("keys", x), keyboard(x[0], x[1:]); assert got == want, f"{x[:20].hex(' ')}: {got[:40]!r}, not {want[:40]!r}"
ALL = {"screen": screen, "keys": keys}
def one(a):
    name, i = a
    try: ALL[name](random.Random(f"{name} {i}"), i)
    except AssertionError as e: return f"BAD {name}, case {i}: {e}"
def main():
    names = sys.argv[3:] or list(ALL); jobs = [(n, i) for n in names for i in range(N)]
    with __import__("multiprocessing").Pool() as p: bad = [r for r in p.imap_unordered(one, jobs, 8) if r]
    print("\n".join(bad[:5])); [print(f"{n}: {N} cases, {sum(b.startswith('BAD ' + n + ',') for b in bad)} bad") for n in names]; sys.exit(bool(bad))
if __name__ == "__main__": main()
