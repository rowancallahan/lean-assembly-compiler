"""struct11.py : structures ALONE (no enum, no `Bool`): the ideas of mix6.py, new9.py and ns10.py for a compiler that has nothing else, two structures of one shape, and headers.  See attack.py."""
import itertools, re
S = "structure P where\n  x : UInt64\n  y : UInt64\nstructure Q where\n  x : UInt64\n  y : UInt64\nstructure R where\n  p : P\n  u : UInt64\n  q : Q\n"
F = """def f (a : UInt64) : P := ⟨a, a + 1⟩
def fq (a : UInt64) : Q := ⟨a + 2, a⟩
def fr (a b : UInt64) : R := ⟨f a, b, fq b⟩
def kp (p : P) : UInt64 := p.x * 3 - p.y
def kq (q : Q) : UInt64 := q.x * 5 - q.y
def kr (r : R) (a : UInt64) : UInt64 := r.u + a * r.p.x
def k2 (a b : UInt64) : UInt64 := a * 10 - b
def swap (p : P) : P := ⟨p.y, p.x⟩
def tup (a : UInt64) : UInt64 × UInt64 := (a, a + 7)
def l : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => l n (a + 1)
"""
H = "def h (p : P) (q : Q) (r : R) (t : UInt64 × UInt64) (a b : UInt64) : UInt64 :=\n  "; C = "\ndef g (a b : UInt64) : UInt64 := h (f a) (fq b) (fr b a) (a, b) a b"; M = "\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
def pr(b, extra=""): return S + F + extra + H + b + C + M
V = {"UInt64": ["a", "5", "p.x", "r.p.y", "(5 - 7)", "(kq q)", "(f a).y", "(match a with | 3 => b | _ => 5)", "(if a < 3 then 5 else b)"], "P": ["p", "r.p", "(f a)", "(P.mk a 5)", "⟨a, 5 - 7⟩", "{ x := a, y := b }", "{ p with y := 3 }", "(if a < b then p else r.p)", "(swap p)", "(let z := p; z)", "(match a with | 3 => p | _ => f b)"],
     "Q": ["q", "r.q", "(fq a)", "(Q.mk a 5)"], "R": ["r", "(fr a b)", "⟨p, a, q⟩", "{ r with p := p }", "{ r with p := { p with x := b } }", "(R.mk (f a) 5 q)"], "T": ["t", "(tup a)", "(a, b)"]}
FN = {"UInt64": ["f", "k2 5", "l 3"], "P": ["kp", "swap"], "Q": ["kq"], "R": ["kr"], "T": ["tup"]}
W = {"f": "kp (E)", "k2 5": "E", "l 3": "E", "kp": "E", "swap": "kp (E)", "kq": "E", "kr": "(E) 5", "tup": "let (c, d) := E; c - d"}
def use(e): return [f"{e} + 1", f"kp {e}", f"kq {e}", f"kr {e} 3", f"let z := {e}; b", f"let z := {e}; z >>> 60", f"let z := {e}; if 5 < z then 1 else 2", f"let z : UInt64 := {e}; 64 - z", f"let z : P := {e}; z.y", f"let z : Q := {e}; z.y", f"let z : R := ⟨{e}, a, q⟩; z.p.x", f"let z : R := ⟨p, {e}, q⟩; z.u >>> 1", f"match {e} with | 0 => 5 | _ => b", f"match {e} with | ⟨c, d⟩ => c - d", f"1 <<< {e}", f"let (c, d) := {e}; c - d", f"if {e} < 5 then 1 else 2", f"if {e} = {e} then 1 else 2"]
def ideas():
    I = {k: [] for k in ("s pipes", "s operators", "s scrutinees", "s conditions", "s nested", "s numbers", "s fields of calls", "s destructuring", "s destructuring let", "s nested patterns", "s same shape", "s counter places", "s holes", "s namespace", "s headers", "s tuples")}
    for T, xs in V.items():
        for x in xs:
            for fn in FN[T]:
                for e in (f"{x} |> {fn}", f"{fn} <| {x}", f"{fn} $ {x}", f"{fn} {x}", f"{x} |> fun z => {fn} z", f"{x} |> {fn} |> k2 1", f"k2 1 <| {fn} {x}"):
                    I["s pipes"] += [(e, pr(w.replace("E", e))) for w in (W[fn], f"let z := {'(E) 5' if fn == 'kr' else 'E'}; b")]
    for x in [y for T in V for y in V[T]]:
        I["s operators"] += [(z, pr(z)) for e in (f"max {x} a", f"max a {x}", f"min {x} {x}", f"~~~{x}", f"-{x}", f"UInt64.add {x} a", f"UInt64.sub a {x}", f"{x} + a", f"a - {x}", f"{x} >>> 1", f"1 <<< {x}", f"a &&& {x}", f"- {x} + a", f"~~~ {x} >>> 60", f"max {x} 5 - 3") for z in (e, f"let z := {e}; b", f"let z := {e}; z >>> 60")]
        I["s scrutinees"] += [(f"{x}: {w}", pr(w.replace("E", x))) for w in ("match E with | 5 | 7 => 1 | _ => a", "match E, a with | 5, 7 => 1 | _, _ => a", "match a, E with | 5, _ => 1 | _, 7 => 2 | _, _ => a", "match E with | z => b", "match E with | z => z.x", "match E with | ⟨c, d⟩ => c - d", "match E with | ⟨c, _⟩ => c", "match E with | (c, d) => c - d", "match E, a with | ⟨c, d⟩, 5 => c | _, _ => d", "match E with | ⟨c, d, e⟩ => c.x - d + e.y", "match E with | _ => a", "match E with | ⟨c, d⟩ => match c with | 0 => d | _ => c")]
        I["s conditions"] += [(f"{x}: {w}", pr(w.replace("E", x))) for w in ("if E = E then 1 else 2", "if E ≠ a then 1 else 2", "if E < 5 then 1 else 2", "if 5 - 7 < E then 1 else 2", "if E == a then 1 else 2", "if a < b && E = 5 then 1 else 2", "if a < b ∨ ¬ (E = 5) then 1 else 2", "if E ≤ E then E else a", "if !(E == 5) then 1 else 2")]
    U = ["{ x := 5 - 7, y := a }.x", "(let z := a; z)", "(let z := 5; z)", "(let z : UInt64 := 5 - 7; z)", "a |> k2 1", "k2 1 <| a", "if a < 3 then 5 - 7 else a", "(match a with | 3 => 5 | _ => 7)", "match a with | 3 => 5 - 7 | _ => b", "p.x - p.y", "(f a).x", "max a 5", "-a", "~~~a", "l 3 a", "kp ⟨a, 5 - 7⟩", "p", "q", "t", "t.1", "r.p", "r.p.x", "5 - 7", "7 + (a <<< 3)", "a <<< (3 - 5)"]
    for v in ("{ x := U1, y := U2 }", "⟨U1, U2⟩", "{ p with x := U1 }", "P.mk U1 U2", "P.mk (U1) (U2)"):
        for u in U:
            for e in (v.replace("U1", u).replace("U2", "a"), v.replace("U1", "a").replace("U2", u)):
                I["s nested"] += [(f"{e} in {w}", pr(w.replace("E", e))) for w in ("kp (E)", "let z : P := E; z.x >>> 60", "let z : P := E; if z.x < z.y then 1 else 2", "let z := swap (E); z.x", "let z : R := ⟨E, 5, q⟩; z.p.y", "let z : R := { r with p := E }; if 5 < z.p.x then 1 else 2", "let z : P := if a < 3 then E else p; z.x", "let z : P := match a with | 3 => E | _ => p; z.y", "let z := E; z.x", "match (E) with | ⟨c, d⟩ => c - d")]
    for b in ("r", "(fr a b)", "p", "(f a)", "q", "t", "(tup a)", "r.p", "(if a < b then r else fr a b)", "(R.mk p 5 q)", "(P.mk a b)", "(swap p)", "(swap (f a))", "a", "(5)", "(f a |> swap)", "(fr a b).p", "(r)", "(f)"):
        for n in ("1", "2", "3", "4", "0", "1.1", "1.2", "1.3", "3.1", "3.2", "p.1", "q.2", "p.x", "3.x", "x", "u", "p", "01", "fst", "snd", "1 + 1"):
            I["s fields of calls" if b[0] == "(" else "s numbers"] += [(f"{b}.{n} {w[:24]}", pr(w)) for w in use(f"{b}.{n}")]
    PT = ["⟨c, d, e⟩", "⟨c, d⟩", "⟨c, d, e, i⟩", "⟨c, _, e⟩", "⟨_, _, _⟩", "⟨c, c, e⟩", "⟨⟨c, d⟩, e, i⟩", "⟨c, 5, e⟩", "⟨c, (d), e⟩", "(c, d, e)", "{ p := c, u := d, q := e }", "R.mk c d e", ".mk c d e", "⟨x, y, p⟩", "⟨p, u, q⟩", "⟨r, a, b⟩", "⟨f, kp, l⟩", "⟨P, d, e⟩", "⟨c, d, e⟩ | ⟨c, d, e⟩", "c", "_"]
    EX = ["c.x - d + e.y", "kp c + d", "kq c", "kp e", "c", "d >>> 60", "64 - d", "if 5 < d then 1 else 2", "a", "p.x", "kp p", "r.u", "match d with | 0 => 1 | _ => 2", "let d := c; kp d", "swap c |> kp", "kp { c with x := d }", "x + y", "u", "f a |> kp", "e.1 - e.2", "l 3 d", "i"]
    for p in PT:
        for e in EX:
            I["s destructuring"] += [(f"{s} {p} {e}", pr(f"match {s} with | {p} => {e}")) for s in ("r", "fr a b", "(r)")] + [(f"eq {p} {e}", S + F + f"def kk : R → UInt64 → UInt64\n  | {p}, a => {e}\n" + "def g (a b : UInt64) : UInt64 := kk (fr a b) b" + M)]
            I["s destructuring let"] += [(f"let {p} {e}", pr(f"let {p} := r; {e}")), (f"let z := match {p} {e}", pr(f"let z := match r with | {p} => {e}; b")), (f"in shift {p} {e}", pr(f"let z := match r with | {p} => {e}; z >>> 60")), (f"arg {p} {e}", pr(f"k2 (match r with | {p} => {e}) 3")), (f"fun {p} {e}", pr(f"r |> fun {p} => {e}"))]
    for a, b, c in itertools.product(("p", "q", "t", "r.p", "r.q", "(f a)", "(fq a)", "(a, b)", "⟨a, b⟩", "{ x := a, y := b }", "P.mk a b", "Q.mk a b", "{ p with x := b }", "{ q with x := b }"), ("P", "Q", "UInt64 × UInt64", ""), ("kp z", "kq z", "z.x - z.y", "z.1 - z.2", "match z with | ⟨c, d⟩ => c - d", "let (c, d) := z; c - d", "let z : R := { r with p := z }; z.p.y", "let z : R := { r with q := z }; z.q.y", "kp { z with x := 1 }", "if a < 3 then kp z else kq z", "let i := if a < 3 then z else p; kp i", "let i := if a < 3 then z else q; kq i")):
        I["s same shape"].append((f"{a} : {b} ; {c}", pr(f"let z{' : ' + b if b else ''} := {a}; {c}")))
    for e in ("kp q", "kq p", "kp t", "kp (tup a)", "kr ⟨p, a, p⟩ 1", "kr ⟨q, a, q⟩ 1", "kr { r with q := p } 1", "kr { r with p := q } 1", "kr ⟨f a, a, fq a⟩ 1", "(if a < 3 then p else q).x", "swap q |> kp", "kp ⟨p.x, q.y⟩", "kp ⟨p, q⟩", "kp ⟨a⟩", "kp ⟨a, b, a⟩", "kr ⟨p, a⟩ 1", "kr ⟨⟨a, b⟩, a, ⟨a, b⟩⟩ 1", "kr ⟨a, b, a, a, b⟩ 1", "P.x p", "P.x q", "kp { q with x := a }", "kp { p, q with x := a }", "kp { p with z := a }", "kp { p with x := a, x := b }", "kp { p with y := a, x := b }", "kp { y := a, x := b }", "kp { x := a }", "kp { x := a, y := b : P }", "kp (⟨a, b⟩ : P)", "kp ⟨a, b,⟩", "kp { x := a, y := b, }", "kp { x, y := b }", "kp default", "kp p.toP", "kp (p)", "kp ((p))"): I["s same shape"] += [(e, pr(e)), ("let " + e, pr(f"let z := {e}; b"))]
    TY = {"P": ("p", "kp p", ["p", "⟨s, 5⟩", "(swap p)", "{ p with y := s }"], "⟨a, 5⟩"), "Q": ("q", "kq q", ["q", "(fq s)", "⟨q.y, 5 - 7⟩"], "(fq a)"), "R": ("r", "r.p.x - r.q.y", ["r", "{ r with u := s }", "⟨r.p, 5 - 7, r.q⟩"], "(fr a b)"), "UInt64": ("a", "a", ["a", "(5 - 7)", "(a + s)"], "7"), "(UInt64 × UInt64)": ("t", "t.1", ["t", "(s, 5)"], "(a, b)"), "UInt64 × UInt64": ("t", "t.1", ["t", "(s, 5)"], "(a, b)")}
    re1 = lambda e, v, n: re.sub(rf"(?<![\w.]){v}(?!\w)", n, e)
    for ts in itertools.product(TY, repeat=2):
        for pos in range(4):
            for k in range(3):
                nm = [TY[t][0] + str(i) for i, t in enumerate(ts)]; ar = [re1(TY[t][2][k % len(TY[t][2])], TY[t][0], n) for t, n in zip(ts, nm)]; us = " + ".join(re1(TY[t][1], TY[t][0], n) for t, n in zip(ts, nm))
                ins = lambda L, x: L[:pos] + [x] + L[pos:]; ty = ins(list(ts) + ["UInt64"], "Nat"); z = ins(nm + ["s"], "0"); st = ins(nm + ["s"], "n + 1"); rec = ins(ar + [f"(s * 3 + {us})"], "n"); arg = ins([TY[t][3] for t in ts] + ["b"], "3")
                for zz, rr, n in ((z, rec, "names"), ([c if c in "0s" else "_" for c in z], rec, "holes"), (z, rec[::-1], "reversed"), (z, [rec[1], rec[0]] + rec[2:], "swapped")):
                    I["s counter places"].append((f"{ts} {pos} {k} {n}", S + F + f"def lp : {' → '.join(ty)} → UInt64\n  | {', '.join(zz)} => s\n  | {', '.join(st)} => lp {' '.join(rr)}\ndef g (a b : UInt64) : UInt64 := lp {' '.join(arg)}" + M))
    for ty, v in (("P", "p"), ("P", "⟨a, 5 - 7⟩"), ("Q", "p"), ("R", "r"), ("UInt64", "(5 - 7)"), ("UInt64", "p"), ("P", "a"), ("P", "(f a)"), ("P", "{ p with x := 5 }")):
        for w in ("let _ : T := V; a", "let _ := V; a", "have _ : T := V; b", "have _ := V; b", "have z := V; z.x", "let _ : T := V; _", "let (_, w) := (V, a); w", "match V with | _ => a", "k9 V", "k9 V + _", "V |> fun _ => a", "let z := V; let _ := z; b", "k8 V V a", "if a < b then (let _ : T := V; a) else b"):
            I["s holes"].append((f"{ty} {v} {w}", pr(w.replace("T", ty).replace("V", v), f"def k9 (_ : {ty}) : UInt64 := 9\ndef k8 (_ _ : {ty}) (_ : UInt64) : UInt64 := 9\n")))
    rn = lambda s: re.sub(r"\bP\b", "P1", s)
    for d in ("x", "y", "mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "sizeOf_spec", "eta", "injEq", "f", "P1", "ndrec", "below", "toP", "_sizeOf_1", "ext", "main"):
        for ns in ("P1", "N1"):
            for b in (f"def {d} (a : UInt64) : UInt64 := a + 5\n", f"def {d} : UInt64 := 5\n", f"structure {d} where\n  z9 : UInt64\n", f"def {d} (p : P) : UInt64 := 77\n"):
                T1 = "structure P where\n  x : UInt64\n  y : UInt64\n"
                for e in ("a - b", "let p : P := ⟨a, b⟩; p.x - p.y", "(P.mk a b).x", f"{d} a", f"let p := P.mk a b; {d} p"):
                    for o in (T1 + b, b + T1): I["s namespace"].append((f"{ns} {d} {e}", rn(f"namespace {ns}\n{o}def g (a b : UInt64) : UInt64 := {e}{M}end {ns}\n")))
    HD = ["structure A where\n  (v w : UInt64)\n", "structure A where\n  v w : UInt64\n", "structure A where\n  v : UInt64 := 3\n", "structure A where\n  mk ::\n  v : UInt64\n", "structure A where\n  make ::\n  v : UInt64\n", "structure A where\n  {v : UInt64}\n", "structure A where\n  v : UInt64;\n", "structure A where v : UInt64\n", "structure A where v : UInt64 w : UInt64\n", "structure A where\n", "structure A\n",
          "structure A extends P where\n  v : UInt64\n", "structure A extends P\n", "structure A (n : Nat) where\n  v : UInt64\n", "structure A : Type where\n  v : UInt64\n", "structure A : Prop where\n  v : UInt64\n", "@[inline] structure A where\n  v : UInt64\n", "@[ext] structure A where\n  v : UInt64\n", "private structure A where\n  v : UInt64\n", "class A where\n  v : UInt64\n", "structure A where\n  private v : UInt64\n",
          "structure A where\n  v : A\n", "structure A where\n  v : P × UInt64\n", "structure A where\n  v : UInt64 × UInt64\n", "structure A where\n  v : (P)\n", "structure A where\n  v : (UInt64)\n", "structure A where\n  v : Nat\n", "structure A where\n  v : UInt64 → UInt64\n", "structure A where\n  v : B\nstructure B where\n  w : UInt64\n", "structure P where\n  v : UInt64\n", "structure A.B where\n  v : UInt64\n", "structure A where\n  a.b : UInt64\n",
          "structure A where\n  _ : UInt64\n", "structure A where\n  v : UInt64\n  v : UInt64\n", "structure A where\n  A : UInt64\n", "structure A where\n  P : UInt64\n", "structure A where\n  f : UInt64\n  kp : UInt64\n", "structure A where\n  UInt64 : UInt64\n  w : UInt64\n", "structure A where\n  v : _\n", "structure A where\n  v : UInt64 -- c\n  /- d -/ w : UInt64\n", "/-- d -/\nstructure A where\n  /-- e -/\n  v : UInt64\n", "structure f where\n  v : UInt64\n", "def A (a : UInt64) : UInt64 := a\nstructure A where\n  v : UInt64\n", "structure A where\n  v : UInt64\ndef A (a : UInt64) : UInt64 := a\n",
          "def h1 {p : P} (a : UInt64) : UInt64 := a\n", "def h1 (p : P := ⟨1, 2⟩) : UInt64 := p.x\n", "def h1 (a : UInt64) := P.mk a a\n", "def h1 (a : UInt64) : (P) := ⟨a, a⟩\n", "def h1 (p : (P)) : UInt64 := p.x\n", "def h1 (p : P × UInt64) : UInt64 := p.2\n", "def h1 (a : UInt64) : P × UInt64 := (⟨a, a⟩, a)\n", "def h1 (p : P) : P := p\n", "def h1 : P := ⟨1, 5 - 7⟩\n", "def h1 (p q : P) : P := q\n", "def h1 (p : P) (p : Q) : UInt64 := p.x\n", "def h1 (P : P) : UInt64 := P.x\n", "def h1 (x : P) : UInt64 := x.x\n", "def h1 (p : P) (P : UInt64) : UInt64 := P\n", "def h1 : P → UInt64 := fun p => p.x\n", "def h1 : P → UInt64 := fun ⟨c, d⟩ => c - d\n", "def h1 : P → Q → UInt64\n  | p, q => p.x - q.y\n", "def h1 (p : P) : UInt64 :=\n  match p with\n  | { x := c, y := d } => c - d\n", "def P.sum (p : P) : UInt64 := p.x + p.y\n", "def h1 (p : List P) : UInt64 := 3\n", "def h1 (p : @P) : UInt64 := 3\n"]
    for k in HD: I["s headers"] += [(k, S + F + k + "def g (a b : UInt64) : UInt64 := a - b" + M), ("used: " + k, S + F + k + ("def g (a b : UInt64) : UInt64 := let z : A := ⟨a⟩; z.v - b" if "A" in k else "def g (a b : UInt64) : UInt64 := kp (f a) - b") + M), ("used 2: " + k, S + F + k + "def g (a b : UInt64) : UInt64 := let z : A := ⟨a, b⟩; z.v - z.w" + M)]
    for e in ("t.1 - t.2", "t.1.1", "t.x", "let (c, d) := t; c - d", "let (c, d) := p; c - d", "let (c, d) := (p, a); c.x - d", "let (c, d) := (f a, 5 - 7); d >>> 60", "let z := (p, q); z.1.x", "let z := (a, b); z.1 - z.2", "(tup a).1", "(tup a).2 - 5", "(a, b).1", "kp ⟨t.1, t.2⟩", "kp t", "match t with | (c, d) => c - d", "match t with | ⟨c, d⟩ => c - d", "match p with | (c, d) => c - d", "let t := (p.x, q.y); t.1 - t.2", "let t : P × UInt64 := (p, a); t.2", "let z : UInt64 × UInt64 := p; z.1", "let z : UInt64 × UInt64 := (p.x, p.y); z.1 - z.2", "let z : P := t; z.x", "let z : P := (a, b); z.x", "let (x, y) := (p.y, p.x); x - y + p.x", "let (p, q) := (p.x, q.x); p - q", "let p := p.x; p + 1", "let p := p.y; let q := q.x; p - q", "let x := 5; p.x + x", "let y := p; y.y"):
        I["s tuples"] += [(e, pr(e)), ("in let " + e, pr(f"let i := ({e}); i >>> 60")), ("in arm " + e, pr(f"match a with | 3 => {e} | _ => b")), ("in arg " + e, pr(f"k2 ({e}) 5"))]
    for p, e in itertools.product(("⟨⟨c, d⟩, e, i⟩", "⟨c, d, ⟨e, i⟩⟩", "⟨⟨c, _⟩, _, _⟩", "⟨P.mk c d, e, i⟩", "⟨c, 5, e⟩ => 1 | ⟨c, d, e⟩", "⟨c, 5, e⟩ => 1 | _"), ("d", "e", "b", "a - d")): I["s nested patterns"].append((p + e, pr(f"match r with | {p} => {e}")))
    I["s limits"] = []
    for n in (1, 2, 3, 8, 9, 10, 11, 20, 40):   # fields: `.1` to `.9` only, `2$` is the last one
        d = "structure A where\n" + "".join(f"  f{i} : UInt64\n" for i in range(1, n + 1)); mk = "⟨" + ", ".join(f"a + {i}" for i in range(n)) + "⟩"; pt = "⟨" + ", ".join(f"c{i}" for i in range(1, n + 1)) + "⟩"
        for i in {1, 2, 8, 9, 10, 11, n, n + 1}:
            I["s limits"] += [(f"{n} fields {e}", d + "def g (a b : UInt64) : UInt64 := " + f"let z : A := {mk}; {e}" + M) for e in (f"z.{i}", f"z.f{i}", f"match z with | {pt} => c{i}", f"(A.mk {' '.join(['a'] * (n - 1) + ['b'])}).f{i}", f"{{ z with f{i} := b }}.f{n}", f"let w : A := {{ z with f{i} := b }}; w.{min(n, 9)} - w.f1")]
    for n in (1, 60, 63, 64, 125, 126, 127, 128, 129, 200, 260):   # long names of fields, variables, structures
        w = "q" * n
        for u in (w, w + "'", w[:-1] + "1" if n > 1 else "q1"):
            for e in (f"z.{w}", f"z.{u}", "z.1", "z.2", f"match z with | ⟨{u}, d⟩ => {w} - d" if u == w else "a", f"let {u} := z; {u}.y"):
                I["s limits"] += [(f"field of {n}: {e[:12]}", f"structure A where\n  {w} : UInt64\n  y : UInt64\ndef g (a b : UInt64) : UInt64 := let z : A := ⟨a, b⟩; {e}" + M), (f"structure of {n}: {e[:12]}", f"structure {w.capitalize()} where\n  {w} : UInt64\n  y : UInt64\ndef g (a b : UInt64) : UInt64 := let z : {w.capitalize()} := ⟨a, b⟩; {e}" + M), (f"two fields {n}", f"structure A where\n  {w} : UInt64\n  {u} : UInt64\ndef g (a b : UInt64) : UInt64 := let z : A := ⟨a, b⟩; z.{w} - z.2" + M)]
    for n in range(1, 14):   # structures in structures
        d = "structure A0 where\n  v : UInt64\n  w : UInt64\n" + "".join(f"structure A{i} where\n  s : A{i - 1}\n  w : UInt64\n" for i in range(1, n + 1)); mk = "⟨" * (n + 1) + "a, b⟩" + ", b⟩" * n
        for e in ("z" + ".s" * n + ".v", "z" + ".1" * (n + 1), "z" + ".s" * n + ".2", "z.w", f"let y : A{n} := {{ z with w := 3 }}; y" + ".s" * n + ".v - y.w", f"let y := z.s; y.w"): I["s limits"].append((f"depth {n} {e[:10]}", d + f"def g (a b : UInt64) : UInt64 := let z : A{n} := {mk}; {e}" + M))
    return I
