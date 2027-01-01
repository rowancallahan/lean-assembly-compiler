#!/usr/bin/env python3
"""named_ops.py NANORUN B2.BIN WORKDIR : `UInt64.add A B` and the nine other names (Nano/Lexer/OpSpec.lean, "NAMES"), in every context of C with every pair of operands of A.  UNPROVEN test glue.
1. Values: the ACCEPTED texts are run as RISC-V code on the inputs of IN; the eight bytes of `g a b` must be Lean's.  Their number is a constant: a rule that refuses more fails here, and a rule that accepts more must be looked at.
2. Types: with UInt64, UInt8 and Nat for a, b and the result, nano accepts exactly when all are UInt64 (numerals: any).  The same with the operators in an ascribed let.
3. MORE: names and ascriptions inside each other, and a program that has names of its own around them."""
import itertools, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
NR, B2, W = map(os.path.abspath, sys.argv[1:4]); os.makedirs(W, exist_ok=True); H = os.path.dirname(os.path.abspath(__file__)); ACCEPTED = 798
OPS = "add sub mul div mod land lor xor shiftLeft shiftRight".split()
C = ['{}', '{} + (b <<< 2)', '(b <<< 2) + {}', '{} + {}', 'if {} < (a >>> 1) then 1 else 2', 'if {} == {} then 1 else 2', 'let s := {}; s + (b <<< 1)', '~~~{}', '{} <<< 2', 'a <<< {}', 'let k := 7; k + {}',
     'match {} with | 3 => a | _ => b', 'f {} 3', '{} + 5 + (b <<< 2)', '5 + {}', 'let k := {}; let n := 5; if n < k then k else n', 'max a b + {}']
A = [('a', 'b'), ('a', '3'), ('3', 'b'), ('5', '3'), ('(a + 1)', '(b <<< 2)'), ('(a <<< 1)', 'b'), ('(f a b)', '(f b a)')]
MORE = ['let s : UInt64 := UInt64.add a b; s + 1', 'let s : UInt64 := UInt64.sub 3 5; s + (a <<< 1)', 'UInt64.add (3 : UInt64) b', 'UInt64.shiftLeft (3 : UInt64) (b : UInt64)', 'UInt64.add (UInt64.sub a (7 : UInt64)) (UInt64.mul b b)',
        'let n : Nat := 3; UInt64.add a (lp n b)', 'let id := a; UInt64.add id b', 'let u : UInt64 := 1; let t := (2 : UInt64); UInt64.xor u (UInt64.lor t (a <<< 3))', 'UInt64.add (UInt64.add (UInt64.add a 1) 2) (UInt64.shiftRight b 3)',
        'let s := (UInt64.add a b, UInt64.sub a b); s.1 * s.2', 'let (p, q) := (UInt64.add a b, UInt64.sub a b); p * q', 'UInt64.add (if a < b then 3 else 4) b', 'UInt64.add (-a) (~~~b)', '-(UInt64.add a b)']
REFUSED = {'UInt64.shiftLeft (3 : UInt64) (b : UInt64)',   # an ascription on a variable: nano reads one only on a number
  'UInt64.add (UInt64.add (UInt64.add a 1) 2) (UInt64.shiftRight b 3)', 'let s := (UInt64.add a b, UInt64.sub a b); s.1 * s.2'}   # refused without the names too: `a + 3 + (b <<< 2)`, `.1` of a pair made in a `let`
IN = [(0, 0), (1, 2), (5, 3), (200, 77), (255, 255), (64, 65)]
DEFS = "def f (x y : UInt64) : UInt64 := x * 3 + y\ndef lp : Nat → UInt64 → UInt64\n  | 0, c => c\n  | n + 1, c => lp n (c * 5 + 1)\n"
OUT = "def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n"
text = lambda e: DEFS + OUT + f"def z (k : UInt64) : UInt64 := if k < 128 then k else 18446744073709551615 - (255 - k)\ndef g (a b : UInt64) : UInt64 := {e}\ndef m (x : List UInt8) : List UInt8 := w (g (z (rd x 0)) (z (rd x 1)))\n"
def nano(k, t):
    """the code, or None: refused"""
    open(f"{W}/{k}.n", "w").write(t); r = subprocess.run([NR, B2, f"{W}/{k}.n", f"{W}/{k}.b", "2000"], capture_output=True, text=True).stderr
    if "status 0" in r: return f"{W}/{k}.b"
    assert "status" not in r and "instructions" in r and "TRAP" not in r, (r, t); return None
def run(k, b):
    o = []
    for x in IN:
        open(f"{W}/{k}.x", "wb").write(bytes(x)); r = subprocess.run([NR, b, f"{W}/{k}.x", f"{W}/{k}.o", "64"], capture_output=True, text=True).stderr; assert "status 0" in r, r
        o.append(list(open(f"{W}/{k}.o", "rb").read()))
    return o
def lean(ts):
    """for each text: None (Lean refuses it) or Lean's outputs on IN"""
    s = open(f"{H}/../../../../Nano/Main/Prelude.lean").read() + "\nset_option autoImplicit false\n" + "".join(f"namespace N{i}\n{t}#eval ({i}, [{', '.join(f'm [{a}, {b}]' for a, b in IN)}])\nend N{i}\n" for i, t in enumerate(ts))
    open(f"{W}/L.lean", "w").write(s); o = subprocess.run([os.environ.get("LEAN", "lean"), "-DmaxErrors=1000000", f"{W}/L.lean"], capture_output=True, text=True).stdout
    assert "maximum number of errors" not in o and "#eval" in s
    d = {int(i): eval(l) for i, l in re.findall(r"\((\d+),\s+(\[\[[\d,\s\[\]]*\]\])\)", o)}; return [d.get(i) for i in range(len(ts))]
def main():
    E = [c.replace("{}", f"(UInt64.{o} {a} {b})") for o, c, (a, b) in itertools.product(OPS, C, A)] + MORE; T = [text(e) for e in E]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as p:
        b = list(p.map(lambda k: nano(k, T[k]), range(len(T)))); acc = [k for k in range(len(T)) if b[k]]; v = dict(zip(acc, p.map(lambda k: run(k, b[k]), acc)))
        L = lean(T); bad = [(E[k], "Lean refuses it" if L[k] is None else ("nano", v[k], "Lean", L[k])) for k in acc if v[k] != L[k]]
        assert not bad, (len(bad), "WRONG ACCEPT OR VALUE", bad[:5])
        n = len(E) - len(MORE); got = sum(k < n for k in acc); assert got == ACCEPTED, (got, "accepted, expected", ACCEPTED, "; of them refused by nano and valid in Lean:", [E[k] for k in range(n) if not b[k] and L[k]][:8])
        assert {E[k] for k in range(n, len(E)) if not b[k]} == REFUSED, [E[k] for k in range(n, len(E)) if not b[k]]
        # types
        Q = []
        for ta, tb, tr in itertools.product(["UInt64", "UInt8", "Nat"], repeat=3):
            for o, (x, y), asc in itertools.product(OPS, [("a", "b"), ("a", "3"), ("3", "b"), ("(a + 1)", "b"), ("a", "(b + 1)")], [0, 1]):
                u = f"UInt64.{o} {x} {y}"; e = f"let s : {tr} := {u}; s" if asc else u
                Q.append((("UInt64" == tr) and (x == "3" or ta == "UInt64") and (y == "3" or tb == "UInt64"), f"def g (a : {ta}) (b : {tb}) : {tr} := {e}\ndef m (x : List UInt8) : List UInt8 := x\n"))
        r = list(p.map(lambda k: nano(f"q{k}", Q[k][1]) is not None, range(len(Q))))
    bad = [q for (want, q), g in zip(Q, r) if want != g]; assert not bad, (len(bad), "the types are not read as Lean reads them", bad[:3])
    print(f"named_ops: {len(E)} texts, {len(acc)} accepted, all with Lean's values on {len(IN)} inputs; {len(Q)} combinations of types, {sum(r)} accepted, as in Lean")
main()
