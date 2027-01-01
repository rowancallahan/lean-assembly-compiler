#!/usr/bin/env python3
"""[B2=FILE] [T=rv,jarm,x86] [N=60] [SEED=1] test.py OUT: one room check per def (Testing/notes/PLAN_ROOM.md).  UNPROVEN test glue.
model.py says from the rules what a program gives and the least work memory it needs.  On RISC-V, ARM and x86-64 (cleanstop/stop_host.c, every byte around watched) each program must
* with exactly that memory give the model's output, with 8 bytes less stop with -12, and change nothing outside; * be refused exactly if a def has more than 250 words open at once (`dp`).
The model asks at every push whether there is room: an answer "no" there is an error of the RULE."""
import os, random, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C = H + "/../../../programs/cleanstop"; V = H + "/../../v2self"; sys.path.insert(0, H)
import model
W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); B2 = os.environ.get("B2", V + "/B2.bin"); N = int(os.environ.get("N", 60)); rng = random.Random(int(os.environ.get("SEED", 1)))
CC = {"rv": ("riscv64-linux-gnu-gcc", ["qemu-riscv64"]), "jarm": ("aarch64-linux-gnu-gcc", ["qemu-aarch64"]), "x86": ("cc", [])}; TS = os.environ.get("T", "rv,jarm,x86").split(",")
def sh(*c, **k): r = subprocess.run(c, capture_output=True, **k); assert r.returncode == 0, (c, r.stdout[-500:], r.stderr[-500:]); return r.stdout
def nano(b, i, o): subprocess.run([W + "/nanorun", b, i, o, "896"], capture_output=True); return open(o, "rb").read()
sh("cc", "-O2", V + "/run/nanorun.c", "-o", W + "/nanorun")
for t in TS: sh(CC[t][0], "-O2", "-static", "-no-pie", C + "/stop_host.c", "-o", f"{W}/stop_{t}")
for d, x, n in ((V + "/native_x86/build_jx86.py", V + "/native_x86/jx86_input.txt", "jx"), (V + "/native_arm/build_jarm.py", V + "/native_arm/jarm_input.txt", "ja")):
    if {"jx": "x86", "ja": "jarm"}[n] not in TS: continue
    sh(sys.executable, d); assert nano(B2, x, f"{W}/{n}.bin"), n
# the compiler up to the ownership stage: its tree
s = open(os.environ.get("SRC", V + "/self_S_input.txt")).read(); s = s[:s.rindex("def m ")] + """def zz1 : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, c, w, i, o => o
  | n + 1, c, w, i, o =>
    if i < bsize w then
      let v := bget w i;
      zz1 n c w (i + 1) (put (put (put (put (put (put (put (put o v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56))
    else o
def m (x : List UInt8) : List UInt8 := zz1 16777216 x (o41 (u10 (y16 (t10 (s10 x))))) 0 []
"""
open(W + "/tree.txt", "w").write(s); TREE = os.environ.get("TREE", W + "/tree.bin"); assert "TREE" in os.environ or nano(B2, W + "/tree.txt", TREE)
# ---- programs
MK = "def mk : Nat → Buf → UInt64 → Buf\n  | 0, b, a => b\n  | n + 1, b, a => mk n (bpush b a) (a + 1)\ndef sum : Nat → Buf → UInt64 → UInt64 → UInt64\n  | 0, b, i, s => s\n  | n + 1, b, i, s => sum n b (i + 1) (s * 3 + bget b i)\n"
def deep(k, x, a="a"): return x if k == 0 else "(" + f"{a} + (" * (k - 1) + f"{a} + {x}" + ")" * k      # k words open around x
def main(e): return f"def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0\n  let b := rd x 1\n  {e}\n"
P = {}
for k in (3, 200, 247, 248, 249, 250):
    P[f"new list, then {k}"] = f"def f (a : UInt64) : UInt64 :=\n  let b := bpush bnew a\n  let c := {deep(k, '(a * a)')}\n  bget b 0 + c\n" + main("put (put [] (f a)) (f b)")
    P[f"longer list by a call, then {k}"] = MK + f"def f (a : UInt64) (n : Nat) : UInt64 :=\n  let b := mk n bnew a\n  let c := {deep(k, '(a * a)')}\n  sum 9 b 0 c\n" + main("put (put [] (f a 3)) (f b 70)")
    P[f"a list made under {k}"] = MK + f"def g (a : UInt64) : UInt64 := sum 9 (mk 40 bnew a) 0 0\ndef f (a : UInt64) : UInt64 := {deep(k, 'g a')}\n" + main("put (put [] (f a)) (f b)")
    P[f"a list grows under {k}"] = MK + f"def f (a : UInt64) (l : Buf) : UInt64 :=\n  {deep(k, '(bsize (bpush l a))')}\n" + main("put (put [] (f a (mk 4 bnew a))) (f b (mk 8 bnew b))")
    P[f"in a loop {k}"] = MK + f"def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s\n  | n + 1, a, s =>\n    let l := mk 12 bnew a\n    let c := {deep(k, '(a * s)')}\n    f n (a + 1) (sum 12 l 0 c)\n" + main("put (put [] (f 3 a 1)) (f 5 b 2)")
    P[f"a list grows into a block used before, under {k}"] = MK + f"def g (a : UInt64) : UInt64 := sum 9 (mk 9 bnew a) 0 0\ndef f (a c : UInt64) (l : Buf) : UInt64 :=\n  {deep(k, '(bsize (bpush l c))')}\n" + main("let l := mk 8 bnew a\n  let c := g a\n  put [] (f b c l)")
    P[f"a block used again under {k}"] = MK + f"def g (a : UInt64) : UInt64 := sum 9 (mk 9 bnew a) 0 0\ndef f (a : UInt64) : UInt64 :=\n  let c := g a\n  {deep(k, 'g c')}\n" + main("put (put [] (f a)) (f b)")
# the table of `dp`, line by line, at the limit
for k in range(245, 254):
    A = " ".join(f"a{i}" for i in range(k - 1)); T = lambda n, y="a": "(" + ", ".join([y] * n) + ")"; q = " × ".join(["UInt64"] * 120); F = f"def h ({' '.join(f'a{i}' for i in range(120))} : UInt64) : UInt64 := a0 + a119\n"
    P[f"+ {k}"] = "def f (a : UInt64) : UInt64 := " + deep(k - 2, "(a * a)") + "\n" + main("put [] (f a)")
    P[f"if, first {k}"] = "def f (a : UInt64) : UInt64 := if " + deep(k - 2, "(a * a)") + " < a then 1 else 2\n" + main("put [] (f a)")
    P[f"if, second {k}"] = "def f (a : UInt64) : UInt64 := if a < " + deep(k - 3, "(a * a)") + " then 1 else 2\n" + main("put [] (f a)")
    P[f"if, then {k}"] = "def f (a : UInt64) : UInt64 := if a < 3 then " + deep(k - 2, "(a * a)") + " else 2\n" + main("put [] (f a)")
    P[f"if, else {k}"] = "def f (a : UInt64) : UInt64 := if a < 3 then 2 else " + deep(k - 2, "(a * a)") + "\n" + main("put [] (f a)")
    P[f"let {k}"] = "def f (a : UInt64) : UInt64 :=\n  let b := " + deep(k - 2, "(a * a)") + "\n  b + 1\n" + main("put [] (f a)")
    P[f"fields {k}"] = f"def f (a : UInt64) : {q} := {T(119)[:-1]}, {deep(k - 121, '(a * a)')})\n" + "def g (a : UInt64) : UInt64 := a\n" + main("put [] (g a)")
    P[f"arguments {k}"] = F + f"def f (a : UInt64) : UInt64 := {deep(k - 120, '(h ' + ' '.join(['a'] * 120) + ')')}\n" + main("put [] (f a)")
    P[f"a variable of 120 words {k}"] = f"def k (p : {q}) : UInt64 :=\n  let (a, b) := p\n  a\ndef f (a : UInt64) (p : {q}) : UInt64 := {deep(k - 120, '(k p)')}\ndef h (a : UInt64) : {q} := {T(120)}\n" + main("let c := h a\n  put [] (f a c)")
    P[f"a call's result {k}"] = f"def h (a : UInt64) : {q} := {T(120)}\ndef k (p : {q}) : UInt64 :=\n  let (a, b) := p\n  a\ndef f (a : UInt64) : UInt64 := {deep(k - 120, '(k (h a))')}\n" + main("put [] (f a)")
    P[f"list write {k}"] = f"def f (a : UInt64) (l : Buf) : Buf := bset l {deep(k - 3, '(a * a)')} 7\n" + main("put [] (bget (f 0 (bpush bnew a)) 0)")
    P[f"loop state {k}"] = f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n {deep(k - 2, '(a * a)')}\n" + main("put [] (f 3 a)")
    P[f"loop end {k}"] = f"def f : Nat → UInt64 → UInt64\n  | 0, a => {deep(k - 2, '(a * a)')}\n  | n + 1, a => f n a\n" + main("put [] (f 3 a)")
for k in (249, 250, 251):   # really k pushes: a tuple of k words
    q = " × ".join(["UInt64"] * k); P[f"tuple {k}"] = f"def f (a : UInt64) : {q} := ({', '.join(['a'] * k)})\n" + "def g : UInt64 :=\n  let p := f 5\n  3\n" + main("let l := put [] a\n  let c := g\n  put l c")
BIG = "def big (a : UInt64) : UInt64 :=\n" + "".join(f"  let y{i} := a + {i}\n" for i in range(245)) + "  y0 + y244\n"
P["a full frame under 240"] = BIG + "def f (a : UInt64) : UInt64 := " + deep(240, "(big a)") + "\n" + main("put (put [] (f a)) (f b)")
P["12 large frames inside each other"] = BIG + "def f0 (a : UInt64) : UInt64 := bget (bpush bnew a) 0 + a\n" + "".join(f"def f{i + 1} (a : UInt64) : UInt64 :=\n" + "".join(f"  let y{j} := a + {j}\n" for j in range(200)) + f"  let l := bpush bnew y3\n  {deep(1 + i * 20, f'(f{i} (y7 + bget l 0))')}\n" for i in range(12)) + main("put [] (f12 a)")
def rand():
    ds = [MK]; fs = [("sum 5 (mk 7 bnew {}) 0 1", 1)]
    for d in range(rng.randrange(2, 7)):
        n = rng.randrange(1, 5); vs = [f"a{i}" for i in range(n)]; L = []; buf = []
        def ex(k):
            r = rng.random()
            if k <= 0 or r < .2: return rng.choice(vs + [str(rng.choice([0, 1, 7, 255, 2 ** 40]))])
            if r < .45: return deep(rng.choice([1, 2, 5, 30, 60]), ex(k - 1), rng.choice(vs))
            if r < .65: return f"({ex(k - 1)} {rng.choice(['+', '-', '*', '^^^', '&&&', '|||', '/', '%'])} {ex(k - 1)})"
            if r < .75: return f"(if {ex(k - 2)} {rng.choice(['<', '==', '>'])} {ex(k - 2)} then {ex(k - 1)} else {ex(k - 1)})"
            if r < .85 and buf: return f"(bget {rng.choice(buf)} {ex(k - 2)})"
            f, m = rng.choice(fs); return "(" + f.format(*[ex(k - 2) for _ in range(m)]) + ")"
        for i in range(rng.randrange(0, 6)):
            if rng.random() < .5: L.append(f"  let l{i} := mk {rng.randrange(0, 60)} bnew ({ex(2)} + a0)\n"); buf.append(f"l{i}")
            else: L.append(f"  let v{i} : UInt64 := {ex(3)}\n"); vs.append(f"v{i}")
        ds.append(f"def g{d} ({' '.join(f'a{i}' for i in range(n))} : UInt64) : UInt64 :=\n" + "".join(L) + f"  {ex(4)} + a0\n"); fs.append((f"g{d} " + " ".join(["{}"] * n), n))
    f, m = fs[-1]; return "".join(ds) + main("put (put [] ({})) ({})".format(f.format(*["a"] * m), f.format(*["b"] * m)))
for i in range(N): P[f"random {i}"] = rand()
def one(a):
    i, (name, t) = a; f = f"{W}/p{i}"; open(f, "w").write(t); b = nano(TREE, f, f + ".tree")
    if not b: return name, "refused before the code generator", 0, 0, ""
    D = model.parse(struct.unpack(f"<{len(b) // 8}Q", b)); d = max(model.dp(D, x[3]) for x in D); fr = max(x[1] for x in D); code = nano(B2, f, f + ".rv"); ok = d <= 250 and fr <= 250
    if bool(code) != ok: return name, f"BAD: open {d}, places {fr}, {'accepted' if code else 'refused'}", d, 0, ""
    if not code: return name, "refused", d, 0, ""
    if "jarm" in TS: assert nano(W + "/ja.bin", f + ".rv", f + ".jarm")
    if "x86" in TS: assert nano(W + "/jx.bin", f + ".rv", f + ".x86")
    ns = []; gap = 1 << 60
    for inp in (b"", bytes([rng.randrange(256), 5])):
        try: L = model.least(D, inp); out, s = model.run(D, inp, L)
        except model.Never as e: return name, f"BAD RULE: a push finds no room: {e}", d, 0, ""
        gap = min(gap, s.low); ns.append(L)
        for t in TS:
            for w, want in ((L, (0, len(out))), (L - 8, (-12, 0)), (L + 8 * rng.randrange(1, 99), (0, len(out))), (max(0, L - 8 * rng.randrange(2, 300)), (-12, 0))):
                r = subprocess.run(CC[t][1] + [f"{W}/stop_{t}", f"{f}.{t}", str(w), "4096", f"{f}.{t}.o"], input=inp, capture_output=True); g = r.stdout.decode().split()
                if r.returncode or (int(g[0]), int(g[1])) != want or g[2] != "outside=0" or g[4] != "kept=0": return name, f"BAD: {t}, input {list(inp)}, {w} bytes of work (least {L}): {r.stdout} exit {r.returncode}, wanted {want}", d, L, ""
                if want[0] == 0 and open(f"{f}.{t}.o", "rb").read() != out: return name, f"BAD VALUE: {t}, input {list(inp)}, {w} bytes", d, L, ""
    return name, "ok", d, max(ns), gap
with ThreadPoolExecutor(os.cpu_count()) as e: Q = list(e.map(one, enumerate(P.items())))
bad = [q for q in Q if q[1].startswith("BAD")]; ok = [q for q in Q if q[1] == "ok"]
for q in bad[:12]: print(*q[:4], sep=" | ")
for q in Q:
    if q[1] == "refused before the code generator" and "random" not in q[0]: print("no test:", q[0]); bad.append(q)
if not bad: assert min(q[4] for q in ok) == 0, "no program comes near the lists: the test covers little"
if os.environ.get("QUICK"): sys.exit(print(f"room: bad {len(bad)}: {bad[0][0]}: {bad[0][1][:150]}") or 1 if bad else print("room: bad 0"))
print(f"room: {len(P)} programs: {len(ok)} run, {sum(q[1] == 'refused' for q in Q)} refused for their open words, {sum(q[1].startswith('refused b') for q in Q)} refused earlier; nearest push to the lists {min([q[4] for q in ok] or [-1])} bytes; bad {len(bad)}"); sys.exit(bool(bad))
