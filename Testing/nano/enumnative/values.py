#!/usr/bin/env python3
"""values.py CHECK DIR : every type of value in every place, through every way (named by a `let`, by a parameter, out of an `if`, a `match`, a pair), against Lean: nano accepts => Lean accepts, with the same
results.  Exit 1 otherwise.  EVERY=n: every n-th program."""
import collections, itertools, os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import both
HD = """inductive C where
  | red | green | blue
  deriving DecidableEq
inductive D where | on | off deriving BEq
structure S where
  n : UInt64
  c : C
  p : Bool
structure T where
  y : UInt64
  z : UInt64
def F (y : UInt64) : C := if y % 3 == 0 then .red else if y % 3 == 1 then .green else .blue
def O (y : UInt64) : D := if y < 3 then .on else .off
def ev (y : UInt64) : Bool := y % 2 == 0
def MS (y : UInt64) : S := ⟨y, .green, y < 4⟩
def MT (y : UInt64) : T := ⟨y, y + 1⟩
def hc (c : C) : UInt64 := match c with | .red => 5 | .green => 6 | .blue => 8
def hd (d : D) : UInt64 := match d with | .on => 5 | .off => 6
def hb (p : Bool) : UInt64 := if p then 1 else 2
def hn (n : UInt64) : UInt64 := n + 3
def hs (s : S) : UInt64 := s.n
def ht (t : T) : UInt64 := t.y
def hu (u : Buf) : UInt64 := bsize u
def hl (x : List UInt8) : UInt64 := rd x 0
def h2 (a : UInt64) (p : Bool) (c : C) : UInt64 := if p then a else hc c
"""
V = {"num": ("a", "UInt64"), "lit": ("3", "UInt64"), "enum": ("(F a)", "C"), "ctor": ("C.red", "C"), "enum2": ("(O a)", "D"), "Bool": ("(ev a)", "Bool"), "true": ("true", "Bool"), "cmp": ("(a == b)", "Bool"), "struct": ("(MS a)", "S"), "struct2": ("(MT a)", "T"),
     "Buf": ("(bpush bnew a)", "Buf"), "List": ("x", "List UInt8"), "List2": ("(put [] a)", "List UInt8"), "pair": ("(a, b)", "UInt64 × UInt64"), "pair2": ("(F a, ev b)", "C × Bool"), "Nat": ("n", "Nat")}
W = {"direct": "{P:V}", "let": "let z := V; {P:z}", "typed": "let z : T := V; {P:z}", "twice": "let z := V; let w := z; {P:w}", "if": "{P:(if a < b then V else V)}", "let if": "let z := if a < b then V else V; {P:z}", "match": "{P:(match a with | 0 => V | _ => V)}",
     "pair": "let (z, w) := (V, a); {P:z}", "par": None, "call": None, "in arm": "if a < 3 then (let z := V; {P:z}) else 1", "loop": None}
P = {"arg C": "hc ~", "arg D": "hd ~", "arg Bool": "hb ~", "arg num": "hn ~", "arg S": "hs ~", "arg T": "ht ~", "arg Buf": "hu ~", "arg List": "hl ~", "arg 2": "h2 a ~ .red", "arg 3": "h2 a true ~", "let C": "let q : C := ~; hc q", "let Bool": "let q : Bool := ~; hb q", "let num": "let q : UInt64 := ~; q + 1",
     "let S": "let q : S := ~; q.n", "field n": "let q : S := ⟨~, .red, true⟩; q.n", "field c": "let q : S := ⟨a, ~, true⟩; hc q.c", "field p": "let q : S := ⟨a, .red, ~⟩; hb q.p", "field y": "let q : T := ⟨~, a⟩; q.y + 1", "field unused": "let q : T := ⟨~, a⟩; q.z", "name n": "let q : S := { n := ~, c := .red, p := true }; q.n", "name c": "let q : S := { n := a, c := ~, p := true }; hc q.c",
     "with n": "let r := MS a; let q : S := { r with n := ~ }; q.n", "with c": "let r := MS a; let q : S := { r with c := ~ }; hc q.c", "with p": "let r := MS a; let q : S := { r with p := ~ }; hb q.p", "with unused": "let r := MS a; let q : S := { r with p := ~ }; q.n", "if C": "hc (if a < b then ~ else .blue)", "if C 2": "let q := if a < b then ~ else F b; hc q", "if Bool": "hb (if a < b then ~ else ev b)", "if num": "hn (if a < b then ~ else b)", "if num 2": "let q := if a < b then b else ~; q + 1",
     "arm C": "hc (match b with | 0 => ~ | _ => F b)", "arm Bool": "hb (match b with | 0 => ev b | _ => ~)", "arm num": "hn (match b with | 0 => ~ | _ => b)", "arm of C": "match F b with | .red => ~ | _ => 1", "scrut C": "match ~ with | .red => 1 | _ => 2", "scrut Bool": "match ~ with | true => 1 | false => 2", "scrut num": "match ~ with | 0 => 1 | _ => 2",
     "cond": "if ~ then 1 else 2", "cond and": "if ~ && a < 3 then 1 else 2", "not": "hb (!~)", "== C": "if F b == ~ then 1 else 2", "== C l": "if ~ == F b then 1 else 2", "== ctor": "if ~ == .red then 1 else 2", "== Bool": "if ev b == ~ then 1 else 2", "== num": "if b == ~ then 1 else 2", "== D": "if O b == ~ then 1 else 2", "= C": "if F b = ~ then 1 else 2",
     "+": "~ + 1", "+ r": "1 + ~", "<": "if ~ < 3 then 1 else 2", "result num": "~", "bpush": "bsize (bpush bnew ~)", "bget": "bget (bpush bnew a) ~", "unused": "let q := ~; a", "pair C": "let (q, r) := (~, F b); hc q", "result pair": "let (q, r) := pr ~ a; q + r", "typed unused": "let q : UInt64 := ~; a", "typed C unused": "let q : C := ~; a", "typed Bool unused": "let q : Bool := ~; a", "typed S unused": "let q : S := ~; a", "typed T unused": "let q : T := ~; a", "if unused": "let q := if a < b then ~ else b; a", "if C unused": "let q := if a < b then ~ else F b; a", "if Bool unused": "let q := if a < b then ev a else ~; a",
     "if Buf unused": "let q := if a < b then ~ else bnew; a", "if S unused": "let q := if a < b then ~ else MS a; a", "if T unused": "let q := if a < b then ~ else MT a; a", "arm unused": "let q := match b with | 0 => ~ | _ => b; a", "arm C unused": "let q : C := match b with | 0 => ~ | _ => .red; a", "name y unused": "let q : T := { y := ~, z := a }; q.z", "with y unused": "let r := MT a; let q : T := { r with y := ~ }; q.z", "field c unused": "let q : S := ⟨a, ~, true⟩; q.n",
     "field p unused": "let q : S := ⟨a, .red, ~⟩; q.n", "field n unused": "let q : S := ⟨~, .red, true⟩; hc q.c", "with c unused": "let r := MS a; let q : S := { r with c := ~ }; q.n", "arg unused": "let q := hn ~; a", "arg C unused": "let q := hc ~; a", "+ unused": "let q := ~ + 1; a", "== unused": "let q := a == ~; a", "== C unused": "let q := F a == ~; a", "pair unused": "let (q, r) := (~, b); r", "pr unused": "let (q, r) := pr ~ b; r", "never called": "nc ~ a", "dead arg": "da ~ a", "struct arg": "ht ⟨~, a⟩", "struct arg unused": "tz ⟨~, a⟩", "struct if unused": "let q : T := if a < b then ⟨~, a⟩ else ⟨a, b⟩; q.z", "bget unused": "let q := bget ~ 0; a",
     "loop state": "lp 3 ~ a", "loop state C": "lc 3 ~ a", "loop state B": "lb 3 ~ a"}
EX = "def nc (q a : UInt64) : UInt64 := a\ndef da (q : C) (a : UInt64) : UInt64 := a\ndef tz (t : T) : UInt64 := t.z\ndef pr (a b : UInt64) : UInt64 × UInt64 := (a, b)\ndef lp : Nat → UInt64 → UInt64 → UInt64\n  | 0, s, a => s\n  | n + 1, s, a => lp n (s + a) a\ndef lc : Nat → C → UInt64 → UInt64\n  | 0, s, a => hc s\n  | n + 1, s, a => lc n (F (hc s + a)) a\ndef lb : Nat → Bool → UInt64 → UInt64\n  | 0, s, a => hb s\n  | n + 1, s, a => lb n (!s) a\n"
RES = {"res T": ("T", "ht"), "res T mk": ("T", "ht"), "res C": ("C", "hc"), "res Bool": ("Bool", "hb"), "res S": ("S", "hs"), "res num": ("UInt64", "hn"), "res Buf": ("Buf", "hu")}
def text(v, w, p):
    e, t = V[v]; par = "(a b : UInt64) (x : List UInt8)"
    if p == "res T mk": pl = lambda s: f"⟨{s}, a⟩"
    elif p in RES: pl = lambda s: s
    else: pl = lambda s: P[p].replace("~", s)
    ty = RES[p][0] if p in RES else "UInt64"; pre = ""
    if w == "par": pre = f"def g0 {par} (z : {t}) : {ty} := {pl('z')}\n"; b = f"g0 a b x {e}"
    elif w == "call": pre = f"def g0 {par} : {t} := {e}\n"; b = pl("(g0 a b x)")
    elif w == "loop": pre = f"def g0 : Nat → UInt64 → UInt64 → {t} → {ty}\n  | 0, a, b, z => {pl('z')}\n  | n + 1, a, b, z => g0 n a b z\n"; b = f"g0 3 a b {e}"
    else:
        s = W[w].replace("T :=", t + " :=").replace("V", e); i = s.index("{P:"); d = 0
        for j in range(i + 3, len(s)):   # the closing brace
            d += (s[j] == "{") - (s[j] == "}")
            if d < 0: break
        b = s[:i] + pl(s[i + 3:j]) + s[j + 1:]
        if ty != "UInt64" and w == "in arm": b = b.replace(" else 1", " else " + pl(e))
    if v == "Nat":   # the counter of a loop: the place stands in the clause of n + 1
        stop = {"UInt64": "1", "C": ".red", "Bool": "true", "S": "MS a", "T": "MT a", "Buf": "bnew"}[ty]; pre += f"def gn : Nat → UInt64 → UInt64 → List UInt8 → {ty}\n  | 0, a, b, x => {stop}\n  | n + 1, a, b, x => {b}\n"; b = "gn 3 a b x"
    u = f"def g {par} : {ty} := {b}\n"; c = "(g (rd x 0) (rd x 1) x)"
    return HD + EX + pre + u + f"def m (x : List UInt8) : List UInt8 := put [] ({RES[p][1] + ' ' + c if p in RES else c[1:-1]})\n"
def acc1(z):
    CH, D, k, L = z; f = f"{D}/r{k}"
    for n, i in enumerate(L): open(f"{f}_{n}", "w").write(text(*i))
    open(f + ".list", "w").write("".join(f"{f}_{n}\n" for n in range(len(L)))); open(f + ".ins", "w").write("0 0\n")
    r = [l.split(" ", 1)[1] for l in subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(r) == len(L)
    return [i for i, v in zip(L, r) if v.startswith("ok")]
def accepted(CH, D, I):   # only these go to Lean: the others cannot be wrong accepts
    os.makedirs(D, exist_ok=True)
    with both.Pool(4) as pool: return [x for l in pool.map(acc1, [(CH, D, k, I[k:k + 200]) for k in range(0, len(I), 200)], chunksize=1) for x in l]
if __name__ == "__main__":
    CH, D = map(os.path.abspath, sys.argv[1:3]); I = list(itertools.product(V, W, list(P) + list(RES)))[::int(os.environ.get("EVERY", 1))]
    I = [i for i in I if not (i[0] == "Nat" and i[1] in ("par", "call", "loop"))]; n0 = len(I); I = accepted(CH, D, I); print(n0, "programs, nano accepts", len(I)); R = both.run(CH, D + "/lean", [text(*i) for i in I]); N = len(HD) + len(EX); X, Y = both.report([text(*i)[N:] for i in I], R)
    for S in (X, Y):
        for q, n in enumerate(("value", "way", "place")):
            if S: print("  by", n, dict(collections.Counter(I[i][q] for i in S).most_common(70)))
    c = collections.Counter(i[2] for i, (l, v) in zip(I, R) if v.startswith("ok")); print("  places without an accepted program:", [p for p in list(P) + list(RES) if not c[p]]); sys.exit(1 if X or Y else 0)
