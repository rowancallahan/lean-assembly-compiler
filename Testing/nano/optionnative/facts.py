#!/usr/bin/env python3
"""facts.py DIR [-v] : what Lean 4.35.0-rc3 says about programs with `Option` (Testing/notes/OPTION_DESIGN.md).  Every line is one program: the body of `g` (or whole defs before it).
Written down here: 1 Lean accepts, 0 refuses, with the value for (a, b, o, p) = (3, 5, some 7, none).  Exit 1 if Lean says something else.  No nano: this is the list of what the rules must respect."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); PRE = open(H + "/../../../Nano/Main/Prelude.lean").read()
E = "inductive C where\n  | red | green\n"; P = "structure P where\n  x : UInt64\n  y : UInt64\n"; F = "def f (a : UInt64) : Option UInt64 := if a < 4 then some (a + 1) else none\n"
SHAPE = "inductive S where\n  | circle (r : UInt64)\n  | rect (w h : UInt64)\n  | dot\n"
G = "def g (a b : UInt64) (o p : Option UInt64) : UInt64 := "
def t(body, pre=""): return pre + G + body + "\n"
GROUPS = {
"match": [t(x) for x in (
 "match o with | none => 0 | some x => x + a", "match o with | some x => x + a | none => 0", "match o with | some x => x | _ => 0", "match o with | none => 1 | _ => 2", "match o with | none => 1 | r => match r with | some x => x | none => 2",
 "match o with | none => 1", "match o with | some x => x", "match o with | none => 1 | none => 2 | some x => x", "match o with | some x => x | some y => y | none => 1", "match o with | none => 1 | some x => x | _ => 3",
 "match o with | _ => 3 | none => 1", "match o with | none | some _ => 1", "match o with | some x | none => 1", "match o with | some x | none => x", "match o with | some 7 => 1 | some x => x | none => 2",
 "match o with | some 7 => 1 | none => 2", "match o with | some 7 | none => 1 | some x => x", "match o with | some (x) => x | none => 2", "match o with | (some x) => x | none => 2", "match o with | some x y => x | none => 2", "match o with | some => 1 | none => 2",
 "match o with | none x => 1 | some x => 2", "match o with | .none => 1 | .some x => x", "match o with | Option.none => 1 | Option.some x => x", "match (o) with | none => 1 | some x => x",
 "match o, p with | none, none => 1 | some x, none => x | _, some y => y", "match o with | some a => a | none => a", "match o with | some x => let y := x + 1; y * 2 | none => 0", "match o with\n  | some x => x\n  | none => 0",
 "match some a with | some x => x | none => 0", "match some 3 with | some x => x | none => 0", "match none with | some x => x | none => 0", "match (none : Option UInt64) with | some x => x | none => 0",
 "match (if a < b then some a else none) with | some x => x | none => 0", "match (if a < b then none else some a) with | some x => x | none => 0", "match (if a < b then some 3 else o) with | some x => x | none => 0",
 "match (if a < b then some 3 else none) with | some x => x | none => 0", "match o with | none => 1 | some x => match p with | none => x | some y => y", "match o with | none => match p with | none => 1 | some y => y | some x => x",
 "match o with | none => (match p with | none => 1 | some y => y) | some x => x", "if a < 3 then match o with | none => 1 | some x => x else 7")],
"elaboration": [t(x) for x in (
 "let q := none; a", "let q := none; match q with | none => 1 | some x => x", "let q : Option UInt64 := none; match q with | none => 1 | some x => x", "let q := some a; match q with | none => 1 | some x => x", "let q := some 3; match q with | none => a | some x => a",
 "let q := some 3; match q with | none => a | some x => x", "let q := some 3; match q with | none => a | some x => x + a", "let q : Option UInt64 := some 3; match q with | none => a | some x => x + a", "let q := some (3 : UInt64); match q with | none => a | some x => x + a",
 "let q := some (a + 3); match q with | none => a | some x => x", "let q := some (3 - 5); match q with | none => a | some x => if x < 1 then 1 else 2", "let q : Option UInt64 := some (3 - 5); match q with | none => a | some x => if x < 1 then 1 else 2",
 "let q := if a < b then some a else none; match q with | none => 1 | some x => x", "let q := if a < b then none else some a; match q with | none => 1 | some x => x", "let q := if a < b then none else o; match q with | none => 1 | some x => x",
 "let q := if a < b then some 3 else some a; match q with | none => 1 | some x => x", "let q := if a < b then some 3 else o; match q with | none => 1 | some x => x", "let q := (none, a); a", "let q := o; match q with | none => 1 | some x => x",
 "let k := 3; let q := some k; match q with | none => a | some x => x", "let k := 3; let q := some k; match q with | none => a | some x => a", "let k := 3; let q : Option UInt64 := some k; a", "let k := 3; match o with | none => a | some x => x + k",
 "let v := (match o with | none => 3 | some x => x); if 1 < v then 1 else 2", "let v : UInt64 := match o with | none => 3 | some x => x; if 1 < v then 1 else 2", "let v : UInt64 := match some (b + 1) with | none => 3 | some x => x; if 1 < v then 1 else 2",
 "let v : UInt64 := match (if a < b then some (b + 1) else none) with | none => 3 | some x => x; if 1 < v then 1 else 2", "let v : UInt64 := match (if a < b then none else some (b + 1)) with | none => 3 | some x => x; if 1 < v then 1 else 2",
 "let v : UInt64 := match (if a < b then none else some b) with | none => 3 | some x => x; if 1 < v then 1 else 2", "let q := (match o with | none => some 3 | some x => some x); match q with | none => 1 | some x => x", "let q : Option UInt64 := match o with | none => some 3 | some x => none; match q with | none => 1 | some x => x",
 "let q : Option UInt64 := match b + 1 with | 1 => none | _ => some b; match q with | none => 1 | some x => if 1 < x then 1 else 2", "let q := (match b with | 1 => none | _ => some b); match q with | none => 1 | some x => if 1 < x then 1 else 2",
 "match o with | none => 1 | some x => x <<< 3", "match o with | none => 1 | some x => 3 <<< x", "match o with | none => 1 | some x => 64 + x", "let q := some a; match q with | none => 1 | some x => match 64 + x with | 67 => 1 | _ => 2",
 "let q := if a < b then none else some a; match q with | none => 1 | some x => match 64 + x with | 67 => 1 | _ => 2", "let q := if a < b then none else some a; match q with | none => 1 | some x => x >>> 1", "let q := if a < b then none else some a; match q with | none => 1 | some x => if x < 5 then 1 else 2")],
"values": [t(x) for x in (
 "a + o", "o + 1", "if o then 1 else 2", "let q : UInt64 := o; q", "match o with | 0 => 1 | _ => 2", "match a with | none => 1 | some x => x", "match some a + 1 with | none => 1 | some x => x", "match some (a + 1) with | none => 1 | some x => x",
 "let q : Option UInt64 := a; 1", "let q : Option UInt64 := some o; 1", "let q : Option UInt64 := some; 1", "let q : Option UInt64 := some a b; 1", "let q : Option UInt64 := none a; 1", "let q : Option UInt64 := .some a; match q with | .some x => x | .none => 1",
 "let q : Option UInt64 := .none; 1", "let q : Option UInt64 := Option.some a; 1", "let q : Option UInt64 := ⟨a⟩; 1", "let q : Option UInt64 := some <| a + 1; match q with | none => 1 | some x => x", "let q : Option UInt64 := some $ a + 1; match q with | none => 1 | some x => x",
 "let q : Option UInt64 := a |> some; match q with | none => 1 | some x => x", "let q : Option UInt64 := (some a); 1", "let q : Option UInt64 := some (some a); 1", "let q : Option (Option UInt64) := some none; match q with | none => 1 | some none => 2 | some (some x) => x",
 "let q : Option (Option UInt64) := some (some a); match q with | none => 1 | some r => match r with | none => 2 | some x => x", "let q : Option (UInt64 × UInt64) := some (a, b); match q with | none => 1 | some (x, y) => x * 10 + y",
 "let q : Option (UInt64 × UInt64) := some (a, b); match q with | none => 1 | some z => a")],
"equality": [t(x) for x in (
 "if o == p then 1 else 2", "if o != p then 1 else 2", "if o = p then 1 else 2", "if o ≠ p then 1 else 2", "if o == none then 1 else 2", "if none == o then 1 else 2", "if o = none then 1 else 2", "if o ≠ none then 1 else 2", "if o == some 7 then 1 else 2", "if o = some a then 1 else 2",
 "if some 7 == o then 1 else 2", "if some 3 == some a then 1 else 2", "if o < p then 1 else 2", "if o == 7 then 1 else 2", "if none == none then 1 else 2", "if o == none && p == none then 1 else 2")],
"functions": [t(x) for x in (
 "if o.isSome then 1 else 2", "if o.isNone then 1 else 2", "o.getD 0", "o.getD a + 1", "o.get!", "(o.map (· + 1)).getD 0", "(o <|> p).getD 0", "if let some x := o then x else 0", "if let none := o then 1 else 2", "if let some x := o then x + a else match p with | none => 1 | some y => y",
 "if let some x := p then x", "o.elim 0 fun x => x", "let some x := o | 0; x + 1", "let some x := o | a\n  x + 1", "match o with | none => 0 | some x => g x b none none", "(do let x ← o; let y ← p; pure (x + y)).getD 9", "(do let x ← o; return x + 1).getD 9", "(o.bind fun x => if x < 9 then some (x + 1) else none).getD 0", "if o matches some _ then 1 else 2")],
"names": [t(*x) if isinstance(x, tuple) else x if "def g" in x else t(x) for x in (
 "let none := a; none", "let some := a; some + 1", "let none := a; match o with | none => 1 | some x => x", "let some := a; match o with | none => 1 | some x => x", "let none := a; let q : Option UInt64 := none; 1", "let some := a; let q : Option UInt64 := some a; 1",
 "let none := a; let q : Option UInt64 := .none; 1", "let Option := a; Option", "let Option := a; let q : Option UInt64 := none; 1", "match o with | none => 1 | some none => none", "match o with | none => 1 | some some => some", "match a with | none => none", "match a with | 0 => 1 | some => some",
 ("none a", "def none (a : UInt64) : UInt64 := a\n"), ("some a", "def some (a : UInt64) : UInt64 := a\n"), ("match o with | none => 1 | some x => x", "def none (a : UInt64) : UInt64 := a\n"), ("match o with | none => 1 | some x => x", "def some (a : UInt64) : UInt64 := a\n"),
 ("let q : Option UInt64 := some a; 1", "def some (a : UInt64) : UInt64 := a\n"), ("a", "structure Option where\n  x : UInt64\n"), ("a", "inductive Option where\n  | l | r\n"), ("a", "structure S where\n  some : UInt64\n  none : UInt64\n"),
 ("let c : K := .none; match c with | .none => 1 | .some => 2", "inductive K where\n  | none | some\n"), ("let c : K := .none; match c with | none => 1 | some => 2", "inductive K where\n  | none | some\n"), ("let c : K := none; 1", "inductive K where\n  | none | some\n"),
 ("let c : K := .none; match o with | .none => 1 | .some x => x", "inductive K where\n  | none | some\n"), ("let s : S := ⟨a, b⟩; s.some + s.none", "structure S where\n  some : UInt64\n  none : UInt64\n"),
 "def g (a b : UInt64) (none some : Option UInt64) : UInt64 := match none with | none => 1 | some x => x\n", "def g (a b : UInt64) (o some : Option UInt64) : UInt64 := match o with | none => 1 | some x => x\n", "def g (Option b : UInt64) (o p : Option UInt64) : UInt64 := 1\n")],
"payload": [t(*x) for x in (
 ("let q : Option C := some .red; match q with | none => 1 | some .red => 2 | some .green => 3", E), ("let q : Option C := some .red; match q with | none => 1 | some c => match c with | .red => 2 | .green => 3", E), ("let q := some C.red; match q with | none => 1 | some c => match c with | .red => 2 | .green => 3", E),
 ("let q := some .red; 1", E), ("let q : Option C := some .red; match q with | none => 1 | some .red => 2", E), ("let q : Option C := some a; 1", E), ("let q : Option C := o; 1", E), ("let q : Option P := some ⟨a, b⟩; match q with | none => 1 | some r => r.x + r.y", P),
 ("let q := some (P.mk a b); match q with | none => 1 | some r => r.x * 10 + r.y", P), ("let q := some (P.mk 3 b); match q with | none => 1 | some r => 64 + r.x", P), ("let q : Option P := some { x := a, y := b }; match q with | none => 1 | some ⟨x, y⟩ => x * 10 + y", P), ("let q := some ⟨a, b⟩; 1", P),
 ("let r : P := ⟨a, b⟩; let q := some { r with x := 1 }; match q with | none => 1 | some r => r.x * 10 + r.y", P), ("let r : P := ⟨a, b⟩; let q := some { r with x := 1 }; match q with | none => 1 | some r => match 64 + r.x with | 65 => 1 | _ => 2", P),
 ("let s : S := ⟨a, some b⟩; match s.o with | none => 1 | some x => x", "structure S where\n  x : UInt64\n  o : Option UInt64\n"), ("let s : S := ⟨a, none⟩; match s.o with | none => 1 | some x => x", "structure S where\n  x : UInt64\n  o : Option UInt64\n"), ("let s : S := ⟨a, 7⟩; 1", "structure S where\n  x : UInt64\n  o : Option UInt64\n"),
 ("let q : Option Buf := some bnew; match q with | none => 1 | some r => bsize r", ""), ("let q : Option Bool := some (a == b); match q with | none => 1 | some true => 2 | some false => 3", ""), ("let q : Option Bool := some (a < b); 1", ""), ("let q := some (a < b); 1", ""), ("let q := some (a == b); match q with | none => 1 | some r => if r then 2 else 3", ""),
 ("let q : Option Nat := some 3; match q with | none => 1 | some n => 2", ""))],
"inductive": [t(*x) for x in (
 ("match S.rect a b with | .circle r => r | .rect w h => w * 10 + h | .dot => 0", SHAPE), ("let s := S.rect a 3; match s with | .rect w h => w * 10 + h | _ => 0", SHAPE), ("let s := S.circle (3 - 5); match s with | .circle r => if r < 1 then 1 else 2 | _ => 0", SHAPE), ("let s := .circle a; 1", SHAPE), ("let s : S := .circle a; match s with | .circle r => r | _ => 0", SHAPE),
 ("let s : S := .rect a; 1", SHAPE), ("let s : S := .rect a b a; 1", SHAPE), ("let s : S := .dot a; 1", SHAPE), ("let s : S := .rect (h := a) (w := b); match s with | .rect w h => w * 10 + h | _ => 0", SHAPE), ("match S.rect a b with | .rect w => w | _ => 0", SHAPE), ("match S.rect a b with | .rect _ h => h | _ => 0", SHAPE), ("match S.rect a b with | .rect w w => w | _ => 0", SHAPE), ("match S.rect a b with | .rect .. => 1 | _ => 0", SHAPE),
 ("match S.rect a b with | .rect w h => w | .circle r => r", SHAPE), ("match S.rect a b with | .rect w h | .circle w => w | .dot => 0", SHAPE), ("match S.rect a b with | .rect w _ | .circle w => w | .dot => 0", SHAPE), ("if S.dot == S.dot then 1 else 2", SHAPE), ("if S.circle a == S.circle a then 1 else 2", SHAPE.rstrip("\n") + "\n  deriving BEq\n"), ("let s := S.circle a; s.r", SHAPE), ("let s := S.circle a; s.1", SHAPE), ("let s : S := ⟨a⟩; 1", SHAPE),
 ("match S.rect a b with | .rect circle dot => circle | _ => 0", SHAPE), ("match S.circle a with | S.circle S => S | _ => 0", SHAPE), ("1", "inductive A where\n  | x\ninductive B where\n  | c (A : UInt64) (q : A)\n"), ("1", "inductive A where\n  | x\ninductive B where\n  | c (q : A) (A : UInt64)\n"), ("1", "inductive B where\n  | c (q : B)\n"), ("1", "inductive B where\n  | e\n  | c (q : B)\n"), ("1", "inductive B where\n  | c (r : UInt64) (r : UInt64)\n"),
 ("1", "inductive B where\n  | c (mk rec : UInt64)\n"), ("1", "inductive B where\n  | rec (r : UInt64)\n"), ("match B.c a with | .c r => r", "inductive B where\n  | c : UInt64 → B\n"), ("1", "inductive B\n  | c (r : UInt64) | d\n"), ("1", "inductive B where\n  | c (r : UInt64)\ndef B.c (a : UInt64) : UInt64 := a\n"), ("1", "inductive B where\n  | c (r : UInt64)\ndef B.c.inj (a : UInt64) : UInt64 := a\n"), ("1", "inductive B where\n  | c (r : Option UInt64)\n"))],
"types": [x if "def g" in x else t("match h a with | none => 1 | some x => x", x) for x in (
 F.replace("def f", "def h"), "def h (a : UInt64) : Option UInt64 := match a with | 0 => none | _ => some a\n", "def h (a : UInt64) : Option (UInt64) := some a\n", "def h (a : UInt64) : (Option UInt64) := some a\n", "def h : UInt64 → Option UInt64 := fun a => some a\n", "def h : UInt64 → Option UInt64\n  | 0 => none\n  | a => some a\n",
 "def h (a : UInt64) : Option := none\n", "def h (a : UInt64) : Option UInt64 UInt64 := none\n", "def h (a : UInt64) : Option UInt64 × UInt64 := (none, a)\n" + G + "let (u, v) := h a; v\n", "def k : Nat → UInt64 → Option UInt64\n  | 0, _ => none\n  | n + 1, a => if a == 0 then some a else k n (a - 1)\ndef h (a : UInt64) : Option UInt64 := k 9 a\n",
 "def k : Nat → Option UInt64 → Option UInt64\n  | 0, o => o\n  | n + 1, o => match o with | none => some 1 | some x => k n (some (x + 1))\ndef h (a : UInt64) : Option UInt64 := k 9 none\n", "def h (a : UInt64) : Option UInt64 := a\n", "def h (a : UInt64) : Option UInt64 := do\n  let x ← some a\n  return x + 1\n", "def h (a : UInt64) : Option UInt64 := do\n  if a < 1 then none\n  some a\n")],
}
def ns(i, s): return f"namespace N{i}\n{s}#eval (g 3 5 (some 7) none : UInt64)\nend N{i}\n"
def ask(D, L):
    """per program None (refused) or the value; every program alone in its namespace, one Lean run per 60"""
    import concurrent.futures as cf
    def go(k):
        T = L[k:k + 1]; f = f"{D}/f{k}.lean"; open(f, "w").write(PRE + "\n" + ns(k, T[0]))
        r = subprocess.run(["lean", "-Dlinter.all=false", f], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr
        if "error" in r.stdout: return None, next(l for l in r.stdout.split("\n") if "error" in l).split("error", 1)[1][:110]
        return int(r.stdout.strip().split("\n")[-1]), ""
    with cf.ThreadPoolExecutor(4) as ex: return list(ex.map(go, range(len(L))))
if __name__ == "__main__":
    D = os.path.abspath(sys.argv[1]); os.makedirs(D, exist_ok=True); W = os.path.join(H, "facts.txt"); L = [(g, s) for g, l in GROUPS.items() for s in l]; R = ask(D, [s for _, s in L])
    out = "".join(f"{g} | {'refused' if v is None else v} | " + s.replace(G, "").strip().replace("\n", " ⏎ ") + (f"   -- {m}" if v is None else "") + "\n" for (g, s), (v, m) in zip(L, R))
    if "-w" in sys.argv: open(W, "w").write(out)
    same = [l.split("   --")[0] for l in out.split("\n")] == [l.split("   --")[0] for l in open(W).read().split("\n")]
    print(f"facts: {len(L)} programs, Lean accepts {sum(v is not None for v, _ in R)}; {'as written in facts.txt' if same else 'DIFFERENT from facts.txt'}"); sys.exit(0 if same else 1)
