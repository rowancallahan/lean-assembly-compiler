#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""fuzz.py OUT CHK NANO SESSIONS [SEED]: random sessions; two of three are nasty: screens of a few pixels, splitting until it is refused, closing the last pane, very long names, empty files, odd fonts.
`step` in machine code against `next` of spec/Desk.lean; `paint` and `desk` in machine code against their own Lean text, run by Lean with arrays in place of lists. OUT: made by build.sh, CHK: by check.sh. UNPROVEN test glue."""
import os, random, struct, subprocess, sys
O, C, N, n = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4]); R = random.Random(sys.argv[5] if len(sys.argv) > 5 else "1"); H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/.."); import files
T = O + "/t"; os.makedirs(T, exist_ok=True); sh = lambda *c, **k: subprocess.run(c, check=True, **k)
def build():
    sh("gcc", "-O2", "-static", "-mno-red-zone", H + "/run86.c", "-o", T + "/run86")
    # the same text, with a ByteArray where it says List UInt8
    pre = "def rd (x : ByteArray) (i : UInt64) : UInt64 := if i.toNat < x.size then (x.get! i.toNat).toUInt64 else 0\ndef len (x : ByteArray) : UInt64 := x.size.toUInt64\ndef put (o : ByteArray) (b : UInt64) : ByteArray := o.push b.toUInt8\ndef len' (x : ByteArray) : Nat := x.size\n"
    body = open(H + "/../nano/lib/tree.lean").read()
    for t in "paint", "desk": body += f"namespace P{t}\n" + open(f"{H}/../nano/{t}.lean").read() + f"end P{t}\n"
    main = "partial def loop (i o : IO.FS.Stream) : IO Unit := do\n  let h ← i.read 5; if h.size = 0 then return\n  let n := h[1]!.toNat + 256 * h[2]!.toNat + 65536 * h[3]!.toNat; let mut x := ByteArray.empty; while x.size < n do x := x ++ (← i.read (USize.ofNat (n - x.size)))\n  let y := if h[0]! = 0 then Ppaint.m x else Pdesk.m x; o.write ⟨#[y.size.toUInt8, (y.size / 256).toUInt8, (y.size / 65536).toUInt8, 0]⟩; o.write y; loop i o\ndef main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)\n"
    b = body.replace("List UInt8", "ByteArray"); import re
    b = re.sub(r"(?<!\w)\[\]", "ByteArray.empty", b); assert "Bytes" not in b.replace("ByteArray", "")
    open(T + "/Texts.lean", "w").write(pre + b + main)
    for f, path in (T + "/Texts.lean", ""), (H + "/Answers.lean", C):
        o = T + "/" + os.path.basename(f)[:-5]; e = {**os.environ, "LEAN_PATH": path}; sh("lean", "-Dlinter.all=false", "-R", os.path.dirname(f), "-c", o + ".c", f, env=e); more = []
        if path: sh("lean", "-R", C, "-c", T + "/Desk.c", C + "/Desk.lean", env=e); more = [T + "/Desk.c"]
        sh("leanc", "-O2", o + ".c", *more, "-o", o)
def rnd_font(nasty):
    w, h = (R.choice([1, 2, 5]), R.choice([1, 3, 9])) if nasty else (8, 18); return bytes([w, h]) + R.randbytes(95 * w * h)
def data(nasty, edge=False):
    odd = lambda k: bytes(R.choice([9, 9, 13, 27, 32, 32, 32, 200, 65, 66, R.randrange(256)]) for _ in range(k)).replace(b"\n", b" ")
    word = lambda k: bytes(R.randrange(32, 127) for _ in range(k)); f = [(b"files", 0, b"")]
    for kind in [1, 2, 3] + [R.randrange(1, 4) for _ in range(R.choice([0, 1, 60, 252]) if nasty else 3)]:
        name = word(R.choice([0, 1, 5000]) if nasty and len(f) < 9 else 8)
        if kind == 3: b = b"\n".join((word if R.random() < .5 else odd)(R.choice([0, 1, 90, 3000 if nasty and len(f) < 9 else 30])) for _ in range(45 if edge else R.choice([0, 1, 2, 19, 20, 21, 45]))) + b"\n" * R.randrange(2)
        elif kind == 2:
            w, h = R.randrange(1, 40), R.randrange(1, 40); b = files.ppm(w, h, lambda x, y: R.randbytes(3))
            if nasty: b = R.choice([b, b, b"", b[:R.randrange(len(b))], b"P6\n99999 99999\n255\n", b"P6\n0 0\n255\n", b"P5" + b[2:]])
        else: b = b""
        f.append((name, kind, b))
    return f, files.pack(rnd_font(nasty), rnd_font(nasty) if nasty else rnd_font(True), f)
def lines(f): return [len(b.split(b"\n")) - (b.split(b"\n")[-1] == b"") if k == 3 else 0 for _, k, b in f]
def edge():      # a time at its bounds, with one part that is perhaps none
    v = [R.choice([1900, 2026, 9999]), R.choice([1, 12]), R.choice([1, 31]), R.choice([0, 23]), R.choice([0, 59]), R.choice([0, 59])]; i = R.randrange(9)
    if i < 6: v[i] = R.choice([(1899, 10000), (0, 13), (0, 32), (24, 255), (60, 99), (60, 255)][i])
    return struct.pack("<H5B9x", *v)
TIMES = [struct.pack("<H5B9x", *v) for v in [(1900, 1, 1, 0, 0, 0), (9999, 12, 31, 23, 59, 59), (1899, 1, 1, 0, 0, 0), (10000, 1, 1, 0, 0, 0), (2026, 0, 1, 0, 0, 0), (2026, 13, 1, 0, 0, 0), (2026, 1, 0, 0, 0, 0), (2026, 1, 32, 0, 0, 0), (2026, 1, 1, 24, 0, 0), (2026, 1, 1, 0, 60, 0), (2026, 1, 1, 0, 0, 60), (0, 0, 0, 0, 0, 0)]]
def alone(d, what, pos, time=bytes(16), wide=300): return bytes(64) + struct.pack("<4I", wide, 300, wide, 1) + bytes(16) + struct.pack("<II", 0 if wide < 300 else 100 if what == 1 else 20, 100) + bytes(24) + time + bytes(16) + struct.pack("<BBH", 0, what, pos) + bytes(124) + bytes(512 - 288) + d
CTRL = [9, 22, 19, 23, 24]
J, L = ord("j"), ord("l")      # in every run: the edges that chance may miss: in a text of 45 lines 18, 19, 20 or 21 down and then a page back, to its end by lines and by pages, as far to the right as it goes and back; to the end of the list of files; as many panes as there can be, all closed again
EDGES = [[9, 9] + e for e in [[J] * k + [98] for k in (18, 19, 20, 21)] + [[J] * 50 + [98] * 4, [32] * 4 + [98] * 4, [L] * 17 + [ord("h")] * 17, [J] * 3 + [L] * 16 + [J, 98], [113] + [J] * 12 + [ord("k")]]] + [[22, 9, 19, 9, 9] * 12 + [24] * 17 + [23] * 18]
def events(nasty):
    m = R.randrange(4) if nasty else 9; e = []
    if R.random() < .1: u = R.choice([[106] * 12 + [107, 32, 98, 108], [108] * 12 + [104, 106]]); return [(0, 9)] * 2 + [(0, R.choice(u)) for _ in range(R.randrange(15, 60))]      # up and down in a text
    if R.random() < .1: return [(0, R.choice([22, 19, 22, 19, 9, 24])) for _ in range(R.randrange(40, 90))] + [(0, R.choice([23, 23, 9])) for _ in range(R.randrange(30))]      # to 16 panes, if the screen is large
    for _ in range(R.randrange(5, 60)):
        if R.random() < .1: e.append((1, (bytes(R.choice([R.randrange(256), 0, 23, 59]) for _ in range(16)) if R.random() < .3 else edge()) if nasty else struct.pack("<H5B9x", 2026, R.randrange(1, 13), R.randrange(1, 32), R.randrange(24), R.randrange(60), R.randrange(60))))
        else: e.append((0, R.choice([22, 19, 22, 19, 9]) if m == 0 else R.choice([23, 23, 22]) if m == 1 else R.choice(CTRL) if m == 2 else R.choice([0, 65535, 256 + 9, 27, 13, 106]) if m == 3 and R.random() < .3 else R.choice(CTRL + [ord(c) for c in "jjjjk  bhll+-q"] + [13, 13])))
    return e
def ask(prog, reqs):      # machine code
    p = subprocess.run([T + "/run86", f"{O}/w/{prog}.x86"], input=b"".join(struct.pack("<I", len(r)) + r for r in reqs), stdout=subprocess.PIPE, check=True).stdout; o = []; i = 0
    while i < len(p): k = struct.unpack_from("<I", p, i)[0]; assert k != 0xFFFFFFFF, "gave up"; o.append(p[i + 4:i + 4 + k]); i += 4 + k
    assert len(o) == len(reqs); return o
START = bytes(32) + bytes([1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0]) + bytes(108)
def main():
    if os.path.exists(O + "/files"): sh("lean", "-Dlinter.all=false", "--run", H + "/Table.lean", O + "/files", "4", H + "/../../LICENSE", "6", H + "/../nano/step.lean", env={**os.environ, "LEAN_PATH": C})
    assert n >= len(EDGES); build(); say = []; ses = []
    for i in range(n):
        nasty = i % 3 < 2 and i >= len(EDGES); f, d = data(nasty, i < len(EDGES)); w, h = (R.choice([1, 2, 5, 79, 80, 81, 163, 400, 5000]), R.choice([1, 3, 6, 33, 80, 161, 327, 3000])) if nasty else (R.randrange(200, 500), R.randrange(150, 400)); e = [(0, k) for k in EDGES[i]] if i < len(EDGES) else events(nasty); w, h = (5000, 3000) if i < len(EDGES) else (w, h); ses.append((f, d, w, h, e))
        say.append(" ".join(map(str, [len(f), w, h] + [v for (_, k, _), l in zip(f, lines(f)) for v in (k, l)] + [v for a, b in e for v in ((0, b) if a == 0 else (1, *b))])))
    want = subprocess.run([T + "/Answers"], input="\n".join(say) + "\n", capture_output=True, check=True, text=True).stdout.split(); j = 0; steps, paints, desks = [], [], []; kinds = {}
    for f, d, w, h, e in ses:
        s = START
        def x(ev, s, y=0, c=0, ph=4): a, b = ev; return bytes(24) + struct.pack("<QQ", b if a == 0 else 0, a) + (b if a else bytes(16)) + bytes([ph]) + bytes(7) + struct.pack("<4I", w, h, w, (len(d) + w) % 2) + bytes(16) + struct.pack("<II", y, c) + bytes(24) + s + bytes(512 - 288) + d
        for a, b in e:
            steps.append((x((a, b), s), bytes.fromhex(want[j]), (w, h, a, b))); s = steps[-1][1]; j += 1; kinds[b if a == 0 and b in CTRL else "tick" if a else "other"] = kinds.get(b if a == 0 and b in CTRL else "tick" if a else "other", 0) + 1
            q = bytearray(x((a, b), s)); q[8] = R.choice([160] * 9 + [159]); desks.append(bytes(q))
        y = R.randrange(max(1, h - 99)); paints.append(x(e[-1], s, y, min(100, h - y)))
    assert j == len(want)
    real = files.standard(N)      # in every run: each file of the image alone on a small screen, from its beginning and moved to the right
    for what in range(struct.unpack_from("<I", real, 8)[0]):
        for pos in ([0, 5] if what < 3 else [0, 5, 4096, 4097]): paints.append(alone(real, what, pos))
    paints.append(alone(real, 2, 0, wide=84))      # one letter of the title does not fit
    for v in TIMES: paints.append(alone(real, 1, 0, v))
    for (r, good, what), got in zip(steps, ask("step", [r for r, _, _ in steps])): assert got == good, f"BAD step {what}\nbefore {r[128:288].hex()}\nwant   {good.hex()}\ngot    {got.hex()}"
    print(f"ok   step: {len(steps)} events as the specification says: {kinds}")
    for i, (name, l) in enumerate((("paint", paints), ("desk", desks))):
        p = subprocess.run([T + "/Texts"], input=b"".join(bytes([i]) + struct.pack("<I", len(r)) + r for r in l), stdout=subprocess.PIPE, check=True).stdout; k = 0; total = 0
        for r, got in zip(l, ask(name, l)): m = struct.unpack_from("<I", p, k)[0]; good = p[k + 4:k + 4 + m]; k += 4 + m; total += m; assert got == good, f"BAD {name}: {len(got)} and {len(good)} bytes"
        assert k == len(p); print(f"ok   {name}: {len(l)} runs, {total} bytes as its Lean text says")
if __name__ == "__main__": main()
