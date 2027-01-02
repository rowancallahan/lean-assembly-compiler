#!/usr/bin/env python3
"""fuzz.py NANORUN COMPILER.bin OUT N SEED: random programs that read lists they built (`rd`, `len`, `len'`), nano's machine code against Lean's value.  UNPROVEN test glue.
Traps on purpose: `put` of words above 255 read back, indexes behind the end and near 2^64, the input and built lists in one expression, new names over `x` and over defs, `List UInt8` for `Bytes` and the other way round, lists in structures, pairs, `Option` and loop states, a list read in the `put` that takes it.  ONLY=k: program k alone, printed.
N = 0: the attacks of cases.txt, each with its verdict: `same` nano and Lean accept it, with one value; `valid` Lean accepts it, nano refuses it; `invalid` both refuse it."""
import os, random, re, subprocess, sys
from multiprocessing import Pool
from pathlib import Path
R = Path(__file__).resolve().parents[3]; NR, B, O, N, SEED = sys.argv[1], sys.argv[2], Path(sys.argv[3]).resolve(), int(sys.argv[4]), int(sys.argv[5])
INPUTS = [b"", b"\xff", b"abc\n", bytes(range(250, 256)) + bytes(5)]
BIG = ["256", "257", "300", "511", "65535", "0xffffffffffffffff", "0x1234567890abcdef"]

class G:
    def __init__(s, r): s.r = r; s.k = 0; s.defs = []; s.readers = []; s.builders = []
    def new(s, p="v"): s.k += 1; return f"{p}{s.k}"
    def num(s): r = s.r; return r.choice(BIG) if r.random() < .3 else str(r.randrange(8))
    def idx(s, l, ws):
        r = s.r; q = r.random()
        if q < .4: return str(r.randrange(4))
        if q < .6: return f"(len {l} - {r.randrange(1, 3)})"
        if q < .7: return r.choice(BIG)
        if q < .8 and ws: return r.choice(ws)
        return f"(rd {l} {r.randrange(3)} &&& 3)"
    def e(s, ls, ws, d=2):
        "a UInt64: ls lists that may be read, ws words"
        r = s.r; q = r.random()
        if d == 0 or q < .15:
            c = [s.num()] + ws + [f"rd {l} {s.idx(l, ws)}" for l in ls] + [f"len {l}" for l in ls]
            return r.choice(c[1:] if len(c) > 1 and r.random() < .8 else c)
        a = lambda: "(" + s.e(ls, ws, d - 1) + ")"
        if q < .5 and ls:
            c = [f for f in s.readers if "x" in ls or "x" not in f[1]]; f = r.choice(c) if c and r.random() < .5 else None
            if f: return " ".join([f[0]] + [r.choice(ls if r.random() < .08 else [l for l in ls if l != "x"] or ls) if t == "l" else ("x" if t == "x" else a()) for t in f[1]])
            l = r.choice(ls); return f"rd {l} {s.idx(l, ws)}"
        if q < .8: return f"{a()} {r.choice(['+', '-', '*', '|||', '^^^', '&&&'])} {a()}"
        if q < .88: return f"{a()} {r.choice(['>>>', '<<<'])} {r.choice(['1', '8', '7', '63'])}"
        return f"if {a()} {r.choice(['<', '≤', '==', '>'])} {a()} then {a()} else {a()}"
    def steps(s, o, ls, ws, k):
        "lines that change the owned list o; its last name"
        r = s.r; t = []; ws = list(ws); ls = list(ls)
        for _ in range(k):
            q = r.random()
            if q < .2: w = s.new("w"); t.append(f"let {w} := {s.e(ls + [o], ws)};"); ws.append(w)
            elif q < .3 and s.builders:
                f, ps = r.choice(s.builders); n = r.choice([o, s.new("o")])
                t.append(f"let {n} := {f} " + " ".join({"l": o, "x": "x"}.get(p) or f"({s.e(ls + [o], ws, 1)})" for p in ps) + ";"); o = n
            elif q < .4: t.append(f"let {o} := if ({s.e(ls + [o], ws, 1)}) < {s.num()} then put {o} ({s.e(ls + [o], ws, 1)}) else {o};")
            else: n = r.choice([o, o, s.new("o")]); t.append(f"let {n} := put {o} ({s.e(ls + [o], ws)});"); o = n
        return t, o, ws
    def reader(s):
        r = s.r; f = s.new("f"); o = r.choice(["o", "x", "q", "l"]); q = r.random(); ty = "Bytes"; L = "List UInt8"; k = r.choice("lllx"); T = lambda c: r.choice([ty, L]) if r.random() < .08 else L if c == "x" else ty
        if q < .35: s.defs.append(f"def {f} ({o} : {T(k)}) : UInt64 := {s.e([o], [])}"); s.readers.append((f, k))
        elif q < .5: s.defs.append(f"def {f} (n : UInt64) ({o} : {T("l")}) : UInt64 := {s.e([o], ['n'])}"); s.readers.append((f, "wl"))
        elif q < .6: s.defs.append(f"def {f} (a b : {ty}) (n : UInt64) : UInt64 := {s.e(['a', 'b'], ['n'])}"); s.readers.append((f, "llw"))
        elif q < .75: k = r.choice(["xl", "ll"]); s.defs.append(f"def {f} (x : {T(k[0])}) (q : {T(k[1])}) : UInt64 := {s.e(['x', 'q'], [])}"); s.readers.append((f, k))
        else:
            c = r.choice([0, 1, 2]); names = [("o", ty), ("i", "UInt64"), ("a", "UInt64")]; names.insert(c, ("N", "Nat")); g = f + "g"
            pat = lambda n: ", ".join(n if y == "N" else y for y, _ in names)
            call = " ".join("n" if y == "N" else "o" if y == "o" else "(i + 1)" if y == "i" else f"({s.e(['o'], ['i', 'a'], 1)} + a)" for y, _ in names)
            s.defs.append(f"def {g} : " + " → ".join(t for _, t in names) + f" → UInt64\n  | {pat('0')} => a\n  | {pat('n + 1')} => if i < len o then {g} {call} else a")
            args = " ".join("(len' o)" if y == "N" else "o" if y == "o" else "0" for y, _ in names)
            s.defs.append(f"def {f} (o : {ty}) : UInt64 := {g} {args}"); s.readers.append((f, "l"))
    def builder(s):
        r = s.r; f = s.new("b"); o = r.choice(["o", "q"]); q = r.random(); ty = "Bytes"; L = "List UInt8"; res = r.choice([ty, L])
        if q < .4:
            t, p, ws = s.steps(o, [], ["n"], r.randrange(1, 4)); s.defs.append(f"def {f} ({o} : {ty}) (n : UInt64) : {res} :=\n  " + "\n  ".join(t + [p])); s.builders.append((f, "lw"))
        elif q < .6:
            t, p, ws = s.steps(o, ["x"], [], r.randrange(1, 3)); s.defs.append(f"def {f} (x : {L}) ({o} : {r.choice([ty, L])}) : {res} :=\n  " + "\n  ".join(t + [p])); s.builders.append((f, "xl"))
        else:
            st = f"put o ({s.e(['o'], ['i'])})"
            s.defs.append(f"def {f}g : Nat → UInt64 → {ty} → {res}\n  | 0, i, o => o\n  | n + 1, i, o => {f}g n (i + 1) ({st})"); s.defs.append(f"def {f} (o : {ty}) (i : UInt64) : {res} := {f}g {r.randrange(1, 5)} i o"); s.builders.append((f, "lw"))
    def prog(s):
        r = s.r
        for _ in range(r.randrange(1, 5)): (s.reader if r.random() < .55 else s.builder)()
        t, o, ws = s.steps("(put [] " + s.num() + ")", [], [], 0); o = "o"; pre = [f"let o := put [] ({s.e(['x'], [])});"]
        inp = ["x"]
        if r.random() < .1: pre.append(f"let x := put [] {s.num()};"); 
        t, o, ws = s.steps(o, inp, [], r.randrange(2, 6)); q = r.random()
        if q < .15:
            s.defs.append("structure S where\n  l : " + r.choice(["Bytes", "List UInt8"]) + "\n  n : UInt64\ndef sf (s : S) : S := let k := rd s.l 0; { s with l := put s.l (" + s.e(["s.l"], ["s.n"]) + "), n := s.n + k }")
            t += [f"let s := sf (sf {{ l := {o}, n := {s.e([o], ws, 1)} }});", "put s.l s.n"]
        elif q < .25:
            s.defs.append("def pf (o : Bytes) (n : UInt64) : List UInt8 × UInt64 := let w := " + s.e(["o"], ["n"]) + "; (put o n, w)")
            t += [f"let (p, w) := pf {o} ({s.e([o], ws, 1)});", f"put p (w + {s.e(['p'], ['w'], 1)})"]
        elif q < .32:
            s.defs.append("def of (o : Bytes) (c : Option UInt64) : List UInt8 := match c with\n  | none => o\n  | some k => put o (" + s.e(["o"], ["k"]) + ")")
            t += [f"of {o} (if ({s.e([o], ws, 1)}) < 9 then none else some ({s.e([o], ws, 1)}))"]
        else: t.append(o)
        body = "\n  ".join(pre + t); bad = r.random()
        if bad < .03: body = body.replace("rd o", "bget o", 1)
        return "\n".join(s.defs) + f"\ndef m (x : List UInt8) : List UInt8 :=\n  {body}\n"

CASES = [c.split("\n", 1) for c in (R / "Testing/nano/readbuilt/cases.txt").read_text().removeprefix("== ").split("\n== ")]
def one(k):
    p = G(random.Random(SEED * 1000003 + k)).prog() if N else CASES[k][1]; f = O / f"{k}.lean"; f.write_text(p); c = O / f"{k}.bin"
    a = subprocess.run([NR, B, f, c, "1900"], capture_output=True, text=True).stderr; ok = "status 0 " in a; assert ok or "nano: program refused" in a, (k, a[-200:])
    assert int(re.search(r"(\d+) instructions", a)[1]) < 10 ** 8, (k, "the compiler takes too long", a[-200:])   # a loop that runs until its fuel is gone
    if not ok: return k, p, None
    out = []
    for i, x in enumerate(INPUTS):
        (O / f"{k}.in").write_bytes(x); a = subprocess.run([NR, c, O / f"{k}.in", O / f"{k}.out", "1900"], capture_output=True, text=True).stderr
        assert "status 0 " in a, (k, a[-200:]); out.append(list((O / f"{k}.out").read_bytes()))
    return k, p, out

def lean(c):
    t = "import Nano.Main.Prelude\nset_option linter.all false\nset_option maxRecDepth 4000\nset_option maxErrors 1000000\n"
    for k, p, _ in c: t += f"namespace P{k}\n{p}\n#eval IO.println \"SEEN\"\n#eval IO.println s!\"RES {k} {{[{', '.join(str(list(x)) for x in INPUTS)}].map m}}\"\nend P{k}\n"
    f = O / f"all{c[0][0]}.lean"; f.write_text(t); r = subprocess.run(["lake", "env", "lean", f], cwd=os.environ.get("LEANDIR", R), capture_output=True, text=True)
    assert r.stdout.count("SEEN\n") == len(c), f"Lean did not get to the end of {f}: exit {r.returncode}, {r.stdout[-300:]} {r.stderr[-300:]}"
    return r.stdout

if __name__ == "__main__":
    O.mkdir(parents=True, exist_ok=True); J = int(os.environ.get("J", 4)); only = os.environ.get("ONLY")
    if only: print(*one(int(only))[1:], sep="\n"); sys.exit()
    M = N or len(CASES)
    with Pool(J) as p: L = list(p.imap(one, range(M), chunksize=4))
    with Pool(J) as p: T = "".join(p.imap(lean, [L[i:i + 200] for i in range(0, M, 200)]))
    V = {int(a): b for a, b in re.findall(r"RES (\d+) (.*)", T)}
    acc = [x for x in L if x[2] is not None]; wrong = [k for k, _, o in acc if k not in V]; diff = [k for k, _, o in acc if k in V and V[k] != str(o)]
    lost = [k for k, _, o in L if o is None and k in V]
    if not N:
        ex = {k: CASES[k][0].split() for k in range(M)}; got = {k: "same" if o is not None and k in V and V[k] == str(o) else "valid" if o is None and k in V else "invalid" if o is None else "WRONG" for k, _, o in L}
        bad = [(ex[k][0], "wanted", ex[k][1], "got", got[k]) for k in ex if got[k] != ex[k][1]]; print(f"readbuilt cases: {M}, other than wanted: {len(bad)}", *bad, sep="\n"); sys.exit(1 if bad else 0)
    print(f"readbuilt fuzz: {N} programs, Lean accepts {len(V)}, nano {len(acc)}; accepted by nano only: {len(wrong)} {wrong[:8]}; another value: {len(diff)} {diff[:8]}; refused though valid: {len(lost)}")
    (O / "lost.txt").write_text("\n".join(map(str, lost))); assert 3 * len(acc) >= len(V), "nano accepts under a third of Lean's programs: the test covers little"; sys.exit(1 if wrong or diff else 0)
