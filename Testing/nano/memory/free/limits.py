#!/usr/bin/env python3
"""limits.py WORKDIR [CODE]: how much of each construct the compiler takes in 256 MB of work memory (after build.py WORKDIR; CODE = B2.bin): each row must compile at the
size that the prototype of the frees reached (300: the largest one tried).  Without frees 42 defs with a `match` were the end.  Run from the repo root."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W = sys.argv[1]; CODE = sys.argv[2] if len(sys.argv) > 2 else 'Testing/nano/v2self/B2.bin'
G = "def g (a b : UInt64) : UInt64 := "; M = "def m (i : List UInt8) : List UInt8 := put [] (g (rd i 0) (rd i 1))\n"; Q = "structure Q where\n  x : UInt64\n  y : UInt64\n"; F = "def f (a : UInt64) : UInt64 := a + 1\n"
def nest(l, m, r, head="", c="{}"): return lambda n: head + G + c.format(l * n + m + r * n) + "\n" + M
def each(f, n, s=""): return s.join(f(i) for i in range(n))
R = {
 "match on a number, n defs": (300, lambda n: each(lambda i: f"def g{i} (a : UInt64) : UInt64 := match a with | 3 => 1 | _ => 0\n", n) + "def m (x : List UInt8) : List UInt8 := put [] (g0 (rd x 0))\n"),
 "nested match in the last arm": (248, nest("match a with | 3 => 1 | _ => ", "b", "")),
 "nested (match) in the last arm": (248, nest("(match a with | 3 => 1 | _ => ", "b", ")")),
 "nested (match) in the first arm": (248, nest("match a with | 3 => (", "b", ") | _ => 2")),
 "nested match (match ..) with": (1, nest("match (", "b", ") with | 3 => 1 | _ => 2")),
 "nested match on an Option": (48, lambda n: G + "let q : Option UInt64 := if a < 9 then some b else none; " + "(match q with | none => 1 | some c => " * n + "b" + ")" * n + "\n" + M),
 "nested match on an enum": (248, lambda n: "inductive K where\n  | red | blue\nderiving DecidableEq\ndef k (a : UInt64) : K := if a < 3 then .red else .blue\n" + G + "(match k a with | .red => 1 | .blue => " * n + "b" + ")" * n + "\n" + M),
 "nested match on a pair": (124, nest("(match a, b with | 3, _ => 1 | _, _ => ", "b", ")")),
 "nested match on a structure": (1, nest("(match p with | ⟨c, d⟩ => c + ", "b", ")", Q, "let p : Q := ⟨a, b⟩; {}")),
 "structures in structures": (112, lambda n: "structure S0 where\n  x : UInt64\n" + each(lambda i: f"structure S{i + 1} where\n  x : S{i}\n", n) + G + "let p : S0 := ⟨a⟩; p.x\n" + M),
 "constructors of an enum": (61, lambda n: "inductive K where\n  " + each(lambda i: f"| r{i} ", n + 1) + "\nderiving DecidableEq\n" + G + f"let k : K := if a < 3 then .r0 else .r{n}; if k == .r{n} then 1 else 2\n" + M),
 "arms (enum)": (61, lambda n: "inductive K where\n  " + each(lambda i: f"| r{i} ", n + 1) + f"\nderiving DecidableEq\ndef k (a : UInt64) : K := if a < 3 then .r0 else .r{n}\n" + G + "match k a with " + each(lambda i: f"| .r{i} => {i} ", n + 1) + "\n" + M),
 "structures and enums, half each": (300, lambda n: each(lambda i: f"structure S{i} where\n  x : UInt64\n" if i % 2 else f"inductive K{i} where\n  | r | s\nderiving DecidableEq\n", n) + G + "a\n" + M),
 "types with fields (sums)": (300, lambda n: each(lambda i: f"inductive K{i} where\n  | r (x : UInt64) | s\n", n) + G + "a\n" + M),
 "enums of 5 names": (300, lambda n: each(lambda i: f"inductive K{i} where\n  | r | s | t | u | w\nderiving DecidableEq\n", n) + G + "a\n" + M),
 "structures, then 20 nested matches": (300, lambda n: each(lambda i: f"structure S{i} where\n  x : UInt64\n", n) + G + "(match a with | 3 => 1 | _ => " * 20 + "b" + ")" * 20 + "\n" + M),
 "structures, each with a def": (300, lambda n: each(lambda i: f"structure S{i} where\n  x : UInt64\ndef f{i} (p : S{i}) : UInt64 := p.x\n", n) + G + "a\n" + M),
 "defs, each a match": (300, lambda n: each(lambda i: f"def f{i} (a : UInt64) : UInt64 := match a with | 3 => 1 | _ => {i}\n", n) + G + "f0 a\n" + M),
 "defs, each a match on an Option": (300, lambda n: each(lambda i: f"def f{i} (q : Option UInt64) : UInt64 := match q with | none => 1 | some c => c\n", n) + G + "a\n" + M),
 "one enum, defs that match on it": (300, lambda n: "inductive K where\n  | r | s\nderiving DecidableEq\n" + each(lambda i: f"def f{i} (k : K) : UInt64 := match k with | .r => 1 | .s => {i}\n", n) + G + "a\n" + M),
 "loops": (300, lambda n: each(lambda i: f"def l{i} : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l{i} n (a + 1)\n", n) + G + "l0 3 a\n" + M),
 "loops with match": (300, lambda n: each(lambda i: f"def l{i} (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | n + 1 => l{i} n (a + 1)\n", n) + G + "l0 3 a\n" + M),
 "defs, each an if": (300, lambda n: each(lambda i: f"def f{i} (a : UInt64) : UInt64 := if a < 3 then 1 else {i}\n", n) + G + "f0 a\n" + M),
 "lets, each a match": (124, lambda n: G + each(lambda i: f"let c{i} : UInt64 := match a with | 3 => 1 | _ => {i}; ", n) + "c0\n" + M),
 "defs": (300, lambda n: each(lambda i: f"def f{i} (a : UInt64) : UInt64 := a + {i}\n", n) + G + f"f{n - 1} a\n" + M),
 "defs that call the one before": (300, lambda n: "def f0 (a : UInt64) : UInt64 := a\n" + each(lambda i: f"def f{i + 1} (a : UInt64) : UInt64 := f{i} a + 1\n", n) + G + f"f{n} a\n" + M),
 "structures": (300, lambda n: each(lambda i: f"structure S{i} where\n  x : UInt64\n", n) + G + "a\n" + M),
 "enums": (300, lambda n: each(lambda i: f"inductive K{i} where\n  | r | s\nderiving DecidableEq\n", n) + G + "a\n" + M),
}
def one(a):
    j, k = a; n, f = R[k]; b = f'{W}/lim{j}'; open(b + '.src', 'w').write(f(n)); open(b + '.out', 'wb').close()
    e = subprocess.run([W + '/nanorun', CODE, b + '.src', b + '.out', '256'], capture_output=True, text=True).stderr
    return None if open(b + '.out', 'rb').read() else (k, n, e.strip()[-120:])
with ThreadPoolExecutor(2) as e: bad = [r for r in e.map(one, enumerate(R)) if r]
[print(*b) for b in bad]; assert not bad, 'a row is below what the prototype reached'
print(f'limits: OK, {len(R)} rows')
