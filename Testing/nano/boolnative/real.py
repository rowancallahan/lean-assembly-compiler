#!/usr/bin/env python3
"""real.py CHECK DIR [EVERY] : programs with `Bool` in nano's front end against REAL Lean (Testing/notes/BOOL_DESIGN.md).  Exit 1 if nano accepts a program that Lean refuses, or computes another value.
Sources: the 224 facts of facts.py; names.py of enumnative with `Bool`, `true`, `false` in place of the enum (a binder with every name in every place); every EVERY-th program of grid.py as the
user would write it, without its two rules, so that nano itself has to refuse what they forbid."""
import os, sys
os.environ["NORULES"] = "1"; H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + "/../enumnative"]
import both, facts, grid, names
M = "def m (x : List UInt8) : List UInt8 := put (put [] (g (rd x 0) (rd x 1) (rd x 0 == 0) (rd x 1 < 9))) (g 7 (rd x 1) true false)\n"
MB = "def b0 (x : UInt64) : Bool := if x < 5 then true else false\n"
def main_of(res):   # the arguments of g without a comparison as a value (`b0`); a result Bool is shown by `hb`
    c = lambda s: f"hb ({s})" if res == "Bool" else s
    return MB + "def m (x : List UInt8) : List UInt8 := put (put [] (" + c("g (rd x 0) (rd x 1) (b0 (rd x 0)) (b0 (rd x 1))") + ")) (" + c("g 7 (rd x 1) true false") + ")\n"
def fact(t, e):
    res = t or ("Bool" if ") : Bool :=" in e.split("def g ")[-1].split("\n")[0] else "UInt64")
    return facts.G + (f"def g (a b : UInt64) (p q : Bool) : {t} := {e}\n" if t else e + "\n") + main_of(res)
def swap(s):
    for a, b in (("C.green", "Bool.true"), ("C.red", "true"), (".red | _", "true | _"), ("| .red", "| true"), ("| .blue", "| false"), (".red", "true"), (".blue", "false"), (".green", "false"), (": C", ": Bool"), ("| 1 => 1 | _ => 2)", "| 1 => 1 | _ => 2)")): s = s.replace(a, b)
    return s
def nam():
    P = "inductive D where\n  | red | green\nstructure S where\n  x : UInt64\n  c : Bool\ndef k (y : UInt64) : UInt64 := y + 5\n"
    U = [swap(u) for u in names.USES] + ["(if true then 1 else 2)", "(let c : Bool := false; if c then 1 else a)"]
    return [P + swap(pl).replace("E", "\0").replace("N", n).replace("\0", u) + names.M for n in names.NAMES + ["not"] for pl in names.PLACES.values() for u in (U if "E" in pl else U[:1])]
def gri(ev): return [grid.HL + grid.text(i, 0, "") + main_of("UInt64") for i in range(0, len(grid.IT), ev)]
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3]); bad = 0
    for n, T in (("facts", [fact(t, e) for l in facts.GROUPS.values() for t, e in l]), ("names", nam()), ("grid", gri(int(sys.argv[3]) if sys.argv[3:] else 9))):
        print(n, end=": ", flush=True); W1, X = both.report(T, both.run(CH, f"{W}/{n}", T)); bad += len(W1) + len(X)
    sys.exit(1 if bad else 0)
