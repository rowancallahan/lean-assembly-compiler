#!/usr/bin/env python3
"""wordtok.py CHECK DIR : where Lean cuts a text into tokens and nano might not.  Four lists.
WORDS that end in a sign.  In Lean `value_of%` is one word: `value_of%b` is the value of `b`, where nano read the remainder of `value_of` and `b` (a WRONG VALUE, 2026-12-29).
The words come from Lean's own table (the tokens of `Init` that start like a name and hold another sign), so new ones are found when Lean gets them.  Every word, and some that are none, at every place where a word can stand, with the sign directly after it and
with a space between.  CHECK = numrule/check.lean: nano accepts => Lean accepts, with the same values.  Such a word directly before `%` must be refused, and every name of more than 3 bytes without a digit (LexSpec.pctW); any other name (`x%8`, `size1%8`), and
every word with a space, must be accepted where it is a plain variable.  Tried too: each word with a letter, a digit, `'` or a dot before or after it, and every name of up to 3 letters in Lean's table.  
SYMBOLS: every token of Lean's that starts with a sign (`<-`, `:=~`), written without spaces in 9 places.  FUN: every word that nano knows in the place of `fun`.  START: words before the first declaration, in programs for which nano writes the
declaration of `Bool` or `Option` in front.  Exit 1 on any finding.  UNPROVEN test glue."""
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
# the words of the language in the list N below
KW = {"if", "then", "end", "open", "fun", "Nat", "true", "none", "exact"}
def programs():
    p = subprocess.run(["lean", "--run", "/dev/stdin"], input=TOK, capture_output=True, text=True); assert p.returncode == 0, p.stderr
    T = [t for t in p.stdout.split("\n") if re.match(r"[A-Za-z_]", t) and not re.fullmatch(r"[A-Za-z_][\w']*", t)]; W = sorted({t[:-1] for t in T if t.endswith("%")}); O = sorted(t for t in T if not t.endswith("%")); assert len(W) >= 30 and "value_of" in W, W
    no = lambda w: len(w) > 3 and not re.search(r"\d", w); assert all(no(w) for w in W + ["json"]), "Lean has a word before % that the rule lets pass"   # LexSpec.pctW
    N = ["a_b", "my_value_of", "value_of'", "x1", "if", "then", "end", "open", "fun", "Nat", "true", "none", "x", "a1", "idx", "size", "count", "Size8", "n'"]; L = []   # no such words of Lean's: names, and words of the language
    for w in W + N:
        for n, (t, plus) in PLACE.items():
            for s in ("%", " %") if plus or w in N else ("%",):
                L.append((("-" if s == "%" and no(w) and "W@" in t else "+" if plus and "?" not in w and w not in KW and (s == " %" or n in ("let", "param", "before a number", "if")) else "?"), f"{w} {n} {s!r}", t.replace("W@", w + s).replace("W", w).replace("@", s)))
    # the words with something before or after them, as a variable
    for v in sorted({v for w in W if "?" not in w for v in ("x" + w, "x'" + w, w + "1", w + "s", w + "'", w[:-1], w[1:]) if v not in W}):
        L.append(("-" if no(v) else "?" if v in KW else "+", f"variant {v}", g(f"let {v} := a; {v}%b")))
    S = sorted({t for t in p.stdout.split("\n") if re.fullmatch(r"[A-Za-z_][\w']{0,2}", t)} | set("abxyzXYZ")); assert len(S) > 20 and "let" in S, S
    for w in S:
        for e in (f"let {w} := a; {w}%b", f"let {w} := a; {w}%7 + b", f"let z := a; z%b + {w}%3"): L.append(("?", f"short {w} {e}", g(e)))
    for w in W:
        for e in (f"let p : P := ⟨a, b⟩; p.{w}%b", f"let p : P := ⟨a, b⟩; p.x%b", f"let x := a; x{w}%b", f"let x := a; x.{w}%b", f"let x := a; 5{w}%b", f"let x := a; x {w}%b", f"let x1 := a; x1%{w}"): L.append(("?", f"beside {w} {e}", g(e, "structure P where\n  x : UInt64\n  y : UInt64\n")))
    for t in O:   # `sepBy(`, `s!`, `by?` ..: the same sign directly after the name of a def and of a variable
        w = re.match(r"[\w']+", t).group(); r = t[len(w):]
        for e in (f"{w}{r}b)", f"{w}{r}b", f"{w} {r}b)", f"{w}{r}"): L += [("?", f"{t} def {e}", f"def {w} (x : UInt64) : UInt64 := x * 3\n" + g(e)), ("?", f"{t} let {e}", g(f"let {w} := a; {e}")), ("?", f"{t} declared", f"def {w}{r}x : UInt64) : UInt64 := x\n" + g(f"{w} a"))]
    # a token without spaces around it (`/-` and `#exit` would hide the programs after them from Lean); `~~~`, `-`, `!` are what may follow and be swallowed
    Y = sorted({t for t in p.stdout.split("\n") if t and not re.match(r"[A-Za-z_]|/-|#exit", t)}); assert {"<-", ":=~", "%["} <= set(Y), Y
    for t in Y:
        for e in (f"a{t}b", f"if a{t}b then 1 else 2", f"if a{t}3 then 1 else 2", f"let x {t}~a; x", f"let x : UInt64 {t}~a; x", f"let x :={t}a; x", f"(let (x, y) := (a{t}, b); x - y)", f"if {t}a < b then 1 else 2", f"let p : P := ⟨a, b⟩; p{t}x"):
            L.append(("?", f"symbol {e}", g(e, "structure P where\n  x : UInt64\n  y : UInt64\n")))
        L += [("?", f"symbol def {t}~~~", f"def g (a b : UInt64) : UInt64 {t}~~a\n" + M)]
    K = "def let UInt64 if then else Nat Buf List UInt8 rd len put bnew bsize bget bset bpush have where structure inductive true false Bool deriving DecidableEq BEq Repr Inhabited Option none some x 5 _ = ≠ ≤ ≥ ∧ ∨ ¬ ! ~~~ - ( ⟨ { · . → ↦ => := | $ <| λ fun".split()
    for k in K:
        c = "+" if k in ("fun", "λ") else "?"
        L += [(c, f"fun {k} first", f"def k : UInt64 → UInt64 := {k} a => a + 1\n" + g("k a - b")), (c, f"fun {k} second", f"def h : UInt64 → UInt64 → UInt64 := fun a => {k} b => a - b\n" + g("h a b")), ("?", f"fun {k} typed", f"def k : UInt64 → UInt64 := {k} (a : UInt64) => a + 1\n" + g("k a - b")),
              ("?", f"fun {k} after ↦", f"def h : UInt64 → UInt64 → UInt64 := fun a ↦ {k} b ↦ a - b\n" + g("h a b"))]
    for r in ("if true then a else b", "a + b", "let o : Option UInt64 := none; match o with | none => a | some x => x", "let c : Bool := a < b; if c then 1 else 2", "if (a < b) == (b < 3) then 1 else 2", "let o : Option UInt64 := some a; match o with | none => 1 | some x => x"):
        for w in ("", "x", "x y", "Bool", "Option", "| z", "x | z", "(q : UInt64)", "x (q : UInt64)", "5", ":=", ";", "deriving Repr", "where", "true", "none", "fun", "if", "let", "x.y", ".x", "x : UInt64", "/- c -/", "/-- c -/", "-- c\n", "private", "\n\n", "@[simp]", "namespace Q end Q", "section\nend\n", "structure Q where\n  z : UInt64\n", "inductive Q where\n  | y | z\n"):
            for s in (" ", "\n"): L.append(("+" if w in ("", "/- c -/", "\n\n") and "==" not in r else "?", f"start {w!r} {r}", w + s + g(r)))
    return W, O, L
if __name__ == "__main__":
    W, O, L = programs(); R = both.run(os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), [t for _, _, t in L]); bad = acc = 0
    for (c, n, t), (l, v) in zip(L, R):
        ok = v.startswith("ok"); acc += ok; e = "wrong accept" if ok and l is None else "wrong value" if ok and v[5:] != l else "must refuse" if c == "-" and ok else "must accept" if c == "+" and l is not None and not ok else ""; assert "DIFFERS" not in v, n; bad += bool(e)
        if e: print("  BAD", e, "|", n, "|", v[:40], "| Lean", l)
    print(f"wordtok: {len(W)} words with % and {len(O)} others in Lean; {len(L)} programs, Lean accepts {sum(l is not None for l, _ in R)}, nano {acc}; bad {bad}"); sys.exit(1 if bad else 0)
