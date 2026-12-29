#!/usr/bin/env python3
"""wordtok.py CHECK DIR : words that end in a sign.  In Lean `value_of%` is one word: `value_of%b` is the value of `b`, where nano read the remainder of `value_of` and `b` (a WRONG VALUE, 2026-12-29).
The words come from Lean's own table (the tokens of `Init` that start like a name and hold another sign), so new ones are found when Lean gets them.  Every word, and some that are none, at every place where a word can stand, with the sign directly after it and
with a space between.  CHECK = numrule/check.lean: nano accepts => Lean accepts, with the same values.  A word directly before `%` or `!` must be refused (LexSpec.step), with a space it must be accepted where it is a plain variable.  Exit 1 otherwise.  UNPROVEN test glue."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../../enumnative"); import both
TOK = """import Lean
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  for s in (Parser.getTokenTable (← importModules #[{ module := `Init }] {} (loadExts := true))).values do IO.println s
"""
M = "def m (i : List UInt8) : List UInt8 := put (put [] (g (rd i 0) (rd i 1))) (g 50 57)\n"
def g(e, pre=""): return pre + "def g (a b : UInt64) : UInt64 := " + e + "\n" + M
# place: (program, must nano accept it with a space); W the word, @ the sign with or without the space before it
PLACE = {"let": (g("let W := a; W@b"), 1), "let typed": (g("let W : UInt64 := a; W@b"), 1), "param": ("def h (W b : UInt64) : UInt64 := W@b\n" + g("h a b"), 1), "right side": (g("let W := a; b + W@b"), 1), "before (": (g("let W := a; W@(b)"), 1),
         "before a number": (g("let W := a; W@7"), 1), "twice": (g("let W := a; W@W"), 1), "if": (g("let W := a; if W@b < 3 then 1 else 2"), 1), "match": (g("let W := a; match W@b with | 1 => 5 | _ => 6"), 1), "in a tuple": (g("let W := a; let (s, t) := (W@b, W@3); s + t"), 1),
         "argument": ("def h (x : UInt64) : UInt64 := x + 1\n" + g("let W := a; h W@b"), 0), "a def": ("def W (x : UInt64) : UInt64 := x * 3\n" + g("W@b"), 0), "a def, applied": ("def W (x : UInt64) : UInt64 := x * 3\n" + g("W a@b"), 0),
         "field": ("structure P where\n  W : UInt64\n  y : UInt64\n" + g("let p : P := ⟨a, b⟩; p.W@b"), 1), "constructor": ("inductive C where\n  | W | z\n" + g("match C.W@b with | .W => 1 | .z => 2"), 0), "pattern": ("inductive C where\n  | W | z\n" + g("match C.z with | .W@b => 1 | .z => 2"), 0),
         "loop": ("def l : Nat → UInt64 → UInt64\n  | 0, W => W@7\n  | n + 1, W => l n (W@100 + 1)\n" + g("l 3 a"), 1), "declared": ("def W@ (x : UInt64) : UInt64 := x\n" + g("a"), 0), "a line": (g("a").replace("def m", "W@\ndef m"), 0), "a type": (g("let x : W@ := a; x"), 0),
         "no variable": (g("W@b"), 0), "after a number": (g("5W@b"), 0), "after )": (g("let W := a; (b)W@b"), 0), "bound": (g("let W@ := a; b"), 0), "alone": (g("let W := a; W@"), 0)}
def programs():
    p = subprocess.run(["lean", "--run", "/dev/stdin"], input=TOK, capture_output=True, text=True); assert p.returncode == 0, p.stderr
    T = [t for t in p.stdout.split("\n") if re.match(r"[A-Za-z_]", t) and not re.fullmatch(r"[A-Za-z_][\w']*", t)]; W = sorted({t[:-1] for t in T if t.endswith("%")}); O = sorted(t for t in T if not t.endswith("%")); assert len(W) >= 30 and "value_of" in W, W
    N = ["a_b", "my_value_of", "value_of'", "x1", "if", "then", "end", "open", "fun", "Nat", "true", "none"]; L = []   # no such words of Lean's: names, and words of the language
    for w in W + N:
        for n, (t, plus) in PLACE.items():
            for s in ("%", " %"):
                L.append((("-" if s == "%" else "+" if plus and w in W + N[:4] else "?"), f"{w} {n} {s!r}", t.replace("W@", w + s).replace("W", w).replace("@", s)))
    for t in O:   # `sepBy(`, `s!`, `by?` ..: the same sign directly after the name of a def and of a variable
        w = re.match(r"[\w']+", t).group(); r = t[len(w):]
        for e in (f"{w}{r}b)", f"{w}{r}b", f"{w} {r}b)", f"{w}{r}"): L += [("?", f"{t} def {e}", f"def {w} (x : UInt64) : UInt64 := x * 3\n" + g(e)), ("?", f"{t} let {e}", g(f"let {w} := a; {e}")), ("?", f"{t} declared", f"def {w}{r}x : UInt64) : UInt64 := x\n" + g(f"{w} a"))]
    return W, O, L
if __name__ == "__main__":
    W, O, L = programs(); R = both.run(os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), [t for _, _, t in L]); bad = acc = 0
    for (c, n, t), (l, v) in zip(L, R):
        ok = v.startswith("ok"); acc += ok; e = "wrong accept" if ok and l is None else "wrong value" if ok and v[5:] != l else "must refuse" if c == "-" and ok else "must accept" if c == "+" and l is not None and not ok else ""; assert "DIFFERS" not in v, n; bad += bool(e)
        if e: print("  BAD", e, "|", n, "|", v[:40], "| Lean", l)
    print(f"wordtok: {len(W)} words with % and {len(O)} others in Lean; {len(L)} programs, Lean accepts {sum(l is not None for l, _ in R)}, nano {acc}; bad {bad}"); sys.exit(1 if bad else 0)
