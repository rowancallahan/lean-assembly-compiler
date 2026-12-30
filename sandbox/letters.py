#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""letters.py LEANDIR [N]: after check.sh LEANDIR. N typed lines, two thirds of them hostile. Three readings must be the same: this one in Python; spec/Typing.lean, run by Lean; and nano's `words` and `rights` of sys.lean, run by Lean, whose records are read here.
letters.py qemu OUT [N]: after build.sh and nano/build.sh: N such lines are typed in QEMU, and the sentence that comes must be the right one; the disk must stay as it is. Its fourth partition is deleted: kind 0, but its numbers are still there."""
import os, random, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[1] != "qemu" else 6000; SEED = 7
LAST = [92159, 2 ** 32 + 5, 2 ** 41, 4095]      # last blocks of disks
def parts(R, last):      # four partitions, some of them absurd
    b = min(last, 2 ** 32 - 1); f = R.randrange(1, b); good = [(f, R.randrange(1, b - f + 2)), (f, b - f + 1), (b, 1), (1, 1)]; odd = [(0, 0), (f, 0), (b, 2), (b + 1 & 0xFFFFFFFF, 1), (2 ** 32 - 1, 2 ** 32 - 1), (0, 5)]
    return [(R.choice([0, 1, 7, 12, 131, 238, 255]), *R.choice(good + good + odd)) for _ in range(4)]      # kind 0: no partition, whatever the numbers are
def number(w): return int(w) if 1 <= len(w) <= 12 and all(c in "0123456789" for c in w) else None
def blocks(w, ps, last):
    if "-" not in w:
        if len(w) != 1 or w not in "1234": return None
        t, f, n = ps[int(w) - 1]; return (f, n) if t and n and f + n <= last + 1 else None
    a, b = (number(y) for y in w.split("-", 1)); return None if a is None or b is None or a > b or b > last else (a, b - a + 1)
OK = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-"
def reading(line, ps, last):
    ws = [w for w in line.split(" ") if w]; k = {"r": [], "w": []}
    while ws and ws[0][1:2] == ":":
        w = ws.pop(0); s = blocks(w[2:], ps, last)
        if w[0] not in "rw" or s is None or len(k[w[0]]) == 8: return "right"
        k[w[0]].append(s)
    if not ws: return "name"
    a, dot, b = ws[0].partition(".")
    if not (1 <= len(a) <= 8 and all(c in OK for c in a) and (not dot or 1 <= len(b) <= 3 and all(c in OK for c in b))): return "name"
    return f"{k['r']} {k['w']}".replace(" ", "").replace("][", "] [")
def lines(R, last):
    n = lambda: R.choice([0, 1, 7, 8, 20, last - 1, last, R.randrange(last + 1)]); good = lambda: R.choice("rw") + ":" + (R.choice("1234") if R.random() < .5 else "%d-%d" % tuple(sorted((n(), n())))); prog = lambda: R.choice(["save", "a.b", "ECHO.X86", "x-1_9", "abcdefgh.abc"])
    if R.random() < 1 / 3: return " ".join([good() for _ in range(R.randrange(4))] + [prog()] + R.choice([[], ["r:3"], ["a", "", "b"]]))
    big = lambda: R.choice([last + 1, 2 ** 32, 2 ** 32 + 1, 2 ** 64, 2 ** 64 + 8, 10 ** 12 - 1, 10 ** 12, 10 ** 13, "0" * 11 + "8", "0" * 12 + "8", "", "+8", "8a", " 8", "0x8", "8-9"])
    bad = lambda: R.choice([f"{R.choice('rw')}:{big()}-{big()}", f"{R.choice('rw')}:{n()}-{big()}", f"{R.choice('rw')}:{big()}-{n()}", f"{R.choice('rw')}:{n()}-{n()}", "r:20-8", "r:", "w:-", "r:-8", "r:8-", "r:0", "r:5", "r:9", "r:12", "r:03", "R:3", "x:3", ":", "::", "r::", "r:3:", "3:r", "r:3-", "r:8--9", "r:8-9-10", "r:3w:3", ":r:3", "r:8-20,30-40", "".join(R.choice("rw:-0123456789.a~!/\\\x7f") for _ in range(R.randrange(1, 14)))])
    name = lambda: R.choice(["", "abcdefghi", "a.bcde", ".a", "a.", "a.b.c", "a/b", "../a", "a:b", "ab:c", "~", ".", "..", prog(), prog()])
    l = R.choice([lambda: [good() for _ in range(R.randrange(3))] + [bad()] + [good() for _ in range(R.randrange(2))] + [prog()], lambda: [good() for _ in range(R.randrange(3))] + [name()], lambda: ["r:1-1"] * R.choice([7, 8, 9]) + ["w:2-2"] * R.choice([0, 7, 8, 9]) + [prog()], lambda: [R.choice(["r:8-20", "r:20-8", "w:8-20"])] * 2 + [prog()], lambda: [bad() for _ in range(R.randrange(1, 9))]])()
    s = (" " * R.randrange(3)).join([""] + [R.choice([" ", "  "]).join(l)]) + " " * R.randrange(3)
    if R.random() < .1: s = (s + R.choice(["x", " ", "9", " r:3"]) * 200)
    return s[:200]
T = """import March
import Typing
import ProgramWords
namespace Try
open Sandbox in
def said (l : Layout) (ws : List (List UInt8)) : String := match meaning l ws with
  | Meaning.badRight => "right" | .badName => "name"
  | .runs k _ _ => let f := fun (sp : List Space) => "[" ++ ",".intercalate (sp.map fun s => s!"({s.first},{s.count})") ++ "]"; f k.read ++ " " ++ f k.write
def split (l : List UInt8) : List (List UInt8) := ((l.splitBy fun a b => (a != 32) == (b != 32)).filter fun w => w.head? != some 32)
def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i).toUInt8
def shown (l : List UInt8) : String := String.join (l.map fun b => let h := Nat.toDigits 16 b.toNat; String.ofList (if h.length < 2 then '0' :: h else h))
end Try
open Try in
def main : IO Unit := do
  for l in (← IO.FS.lines "@F") do
    let f := l.splitOn "|"; let n := fun i => (f.getD i "").toNat!; let line := (f.getD 13 "").toList.map fun c => c.toNat.toUInt8
    let b := le 446 0 ++ (List.range 4).flatMap (fun k => le 4 0xABCDEF ++ le 4 (n (1 + 3 * k) + 0xABCDEF00) ++ le 4 (n (2 + 3 * k)) ++ le 4 (n (3 + 3 * k)))
    let ws := Words.m line; let cells := (List.range 64).flatMap fun i => le 8 (if i = 4 then 6 else if i = 10 then n 0 else if i = 13 then ws.length - 1 else 0)
    let x := cells ++ (ws ++ le (256 - ws.length) 0) ++ (b ++ le (512 - b.length) 0)
    IO.println s!"{Try.said ⟨fun k => Sandbox.table b k, n 0⟩ (Try.split line)}|{Try.shown (Sys.m x)}"
"""
def records(o):      # what the records of `rights` do to the table; which sentence is said
    m = {}; r = [[int.from_bytes(o[i + 4 * j:i + 4 * j + 4], "little") for j in range(4)] for i in range(0, len(o), 16)]
    for i, (a, b, c, k) in enumerate(r):
        if k == 8: return {3: "right", 6: "name"}[m[0]]
        if k == 2: m[a] = b + (c << 32)
    assert m[0x1200020] == 17; t = 0x1338000; row = lambda a, n: "[" + ",".join(f"({m[a + 16 * i]},{m[a + 16 * i + 8]})" for i in range(n)) + "]"
    return row(t + 16, m[t]) + " " + row(t + 144, m[t + 8])
def qemu(out, n):
    sys.path.insert(0, H); import disk, texts, re; from machine import Machine
    img = f"{out}/letters.img"; disk.make(img, f"{out}/sandbox.efi", {"ECHO": open(f"{out}/w/echo.x86", "rb").read()}); f = open(img, "r+b"); f.seek(446 + 16 * 3 + 4); assert f.read(1) != b"\0"; f.seek(-1, 1); f.write(b"\0"); f.close(); before = open(img, "rb").read(); last = disk.BLOCKS - 1; R = random.Random(SEED); count = {}
    at = lambda i: int.from_bytes(before[i:i + 4], "little"); ps = [(before[446 + 16 * k + 4], at(446 + 16 * k + 8), at(446 + 16 * k + 12)) for k in range(4)]; m = Machine(img)
    try:
        m.until("\n$ "); assert m.do("r:4 echo") == texts.T[3], "a deleted partition was taken"; assert m.do("r:3 echo") != texts.T[3]
        for _ in range(n):
            s = re.sub("[^ -~]", "", lines(R, last)); s = re.sub(r"\b(save|a\.b|ECHO\.X86|x-1_9|abcdefgh\.abc)(?= |$)", lambda w: "echo" if R.random() < .7 else w[0], s)[:200]; k = reading(s, ps, last)
            i = 0      # typed with mistakes that Backspace takes away; and Backspace in an empty line, and keys that do nothing
            m.send("\x08\x08")
            while i < len(s):
                j = R.randrange(1, 9); m.send(s[i:i + j]); m.until(s[i:i + j].replace("\\", "\\\\")); i += j
                if i < 190 and R.random() < .3: w = R.choice(["3", "-9", " r:1", "ab"]); m.send(w); m.until(w); m.send("\x08" * len(w)); m.until("\x08 \x08" * len(w))
                if R.random() < .1: m.send(R.choice(["\x01", "\x02", "\x16"]))
            got = m.do("")
            if not s: want = ""
            elif k == "right": want = texts.T[3]
            elif k == "name": want = texts.T[6]
            else:
                r, w = (eval("[" + y + "]") for y in k[1:-1].split("] [")); ok = lambda l, t: all(any(f <= a and a + c <= f + d for f, d in t) for a, c in l)
                if not (ok(r, disk.ALL[0]) and ok(w, disk.ALL[1])): want = texts.T[7]
                elif any(a % 8 or c % 8 for a, c in w): want = texts.T[21]
                else: x = [y for y in s.split(" ") if y and y[1:2] != ":"][0].lower(); want = None if x == "echo" else texts.T[4]
            all_ = [texts.T[i] for i in (3, 4, 5, 6, 7, 21)]; assert got.startswith(want) if want else not any(got.startswith(t) for t in all_), (s, k, want, got); c = "it runs" if want is None else want[:24]; count[c] = count.get(c, 0) + 1
    finally: m.stop()
    assert open(img, "rb").read() == before, "the disk was changed"; print(f"ok   {n} lines typed in QEMU: {count}")
if __name__ == "__main__" and sys.argv[1] == "qemu": qemu(os.path.abspath(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 200)
elif __name__ == "__main__":
    R = random.Random(SEED); L = []
    for _ in range(N): last = R.choice(LAST); ps = parts(R, last); L.append((last, ps, lines(R, last)))
    d = O + "/letters"; os.makedirs(d, exist_ok=True); open(d + "/lines", "w").write("".join("|".join(map(str, [last] + [y for p in ps for y in p])) + "|" + s + "\n" for last, ps, s in L))
    open(d + "/run.lean", "w").write(T.replace("@F", d + "/lines")); env = os.environ | {"LEAN_PATH": f"{O}:{d}"}
    out = subprocess.run(["lean", "--run", d + "/run.lean"], check=True, env=env, cwd=d, capture_output=True, text=True).stdout.splitlines(); assert len(out) == N
    count = {}
    for (last, ps, s), o in zip(L, out):
        spec, rec = o.split("|"); want = reading(s, ps, last); got = records(bytes.fromhex(rec)); assert want == spec == got, (s, last, ps, want, spec, got); w = want if want in ("right", "name") else "runs"; count[w] = count.get(w, 0) + 1
    print(f"ok   {N} lines, three readings the same: {count}")
