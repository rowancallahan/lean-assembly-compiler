#!/usr/bin/env python3
"""holes.py [KIND [EVERY]] : `_` as an expression.  Every PAIR of names or numbers of a program replaced by `_` at the same time, so also a bound name in a pattern and its use in the body (the other sets change one token only); and every name with all its uses.
Lean refuses a `_` whose value it does not find; the danger is that nano reads it as what the pattern's `_` stands for.
old    the rich and small programs of lexgen.py, and programs with every kind of pattern: numbers, enums, structures, pairs, Option, loops, `let`
lists  the programs of listforms.py;  build: those of buildforms.py;  texts: those of textforms.py
As lexgen.py: 0 wrong.  After prep.sh."""
import random, re, sys
import buildforms as B, lexgen as X, listforms as L, textforms as T
from judge import judge
M = "def m (i : List UInt8) : List UInt8 := put [] (g (rd i 0) (rd i 1))\n"; S = "structure S where\n  x : UInt64\n  y : UInt64\n"; C = "inductive C where\n  | red | tw (u v : UInt64)\n"
PAT = [f"def g (a b : UInt64) : UInt64 := {e}\n" + M for e in ("match a with | 3 => b | n => n + b", "match a, b with | 0, n => n | n, k => n - k", "let (c, d) := (a, b); c - d", "match some a with | none => b | some n => n - b", "let c := a; let d := c + b; d - c", "match a with | 0 => b | n => match b with | 0 => n | k => n - k")] + [
 S + "def g (a b : UInt64) : UInt64 := let p : S := ⟨a, b⟩; match p with | ⟨n, k⟩ => n - k\n" + M, S + "def f : S → UInt64 → UInt64\n  | ⟨n, k⟩, c => n - k * c\ndef g (a b : UInt64) : UInt64 := f ⟨a, b⟩ 3\n" + M,
 C + "def f (c : C) (a : UInt64) : UInt64 := match c with | .red => a | .tw n k => n - k\ndef g (a b : UInt64) : UInt64 := f (.tw a b) 3 - f .red a\n" + M, "def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, n, k => n - k\n  | j + 1, n, k => f j (n * 3 + k) n\ndef g (a b : UInt64) : UInt64 := f 3 a b\n" + M,
 "def f : UInt64 → UInt64 → UInt64\n  | 0, n => n\n  | n, k => n - k\ndef g (a b : UInt64) : UInt64 := f a b\n" + M, "def f (j : Nat) (n : UInt64) : UInt64 := match j with | 0 => n | k + 1 => f k (n * 2 + 1)\ndef g (a b : UInt64) : UInt64 := f 3 a - b\n" + M]
LST = ["def f : List UInt8 → UInt64 → UInt64 → UInt64\n  | [], n, k => n - k\n  | b :: t, n, k => f t (n * 3 + b.toUInt64) k\n" + L.IN + "put [] (f i a b)\n", "def f (n : UInt64) (x : List UInt8) (k : UInt64) : UInt64 := match x with\n  | [] => n\n  | b :: t => match b.toUInt64 with | 3 => k | c => c - f n t k\n" + L.IN + "put [] (f a i b)\n"]
BLD = ["def f : List UInt8 → UInt64 → List UInt8\n  | [], n => [n.toUInt8]\n  | b :: t, n => b :: f t (n + 1)\n" + L.IN + "f i a\n", "def f (x : List UInt8) (n : UInt64) : List UInt8 := match x with\n  | [] => []\n  | b :: t => let y := b.toUInt64 + n; [b, y.toUInt8] ++ f t y\n" + L.IN + "f i a\n"]
KIND = {"old": lambda: X.RICH + X.BASE["small"] + X.BASE["wide"] + PAT, "lists": lambda: L.BASE + L.MORE + LST, "build": lambda: B.BASE + BLD, "texts": lambda: T.BASE}
WORD = re.compile(r"[A-Za-z][\w']*(?:\.[A-Za-z][\w']*)*|[0-9][\w]*|\"(?:\\.|[^\"\\])*\""); NO = set("def let if then else match with structure inductive where deriving section namespace end private open".split())
def holes(kind):
    P = {}
    for k, b in enumerate(KIND[kind]()):
        end = b.rfind("def m") if b.rfind("def m") > 0 else 0; body = b[end:].find(":="); A = [x for x in WORD.finditer(b) if x[0] not in NO and (x.start() < end or x.start() > end + body) and not b[:x.start()].endswith("@[")]
        def put(I, what):
            t = b
            for x in sorted(I, key=lambda x: -x.start()): t = t[:x.start()] + "_" + t[x.end():]
            P.setdefault(t, (k, *what))
        for i, x in enumerate(A):
            for y in A[i:]: put({x, y}, (x[0], y[0]))
            same = [y for y in A if y[0] == x[0] and y.start() >= x.start()]; put(same, (x[0], "all")); put(same[:1] + [y for y in A if y[0].startswith(x[0] + ".")], (x[0], "with its fields"))
    return P
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or KIND:
        P = holes(f); A = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if judge(f"holes {f}", A, [P[t] for t in A]): bad.append(f)
    print("holes: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
