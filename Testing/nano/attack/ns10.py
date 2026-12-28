"""ns10.py : the namespace of a type.  Inside `namespace P`, or after `open P`, Lean reads a bare `x` as the field `P.x` and `red` as the constructor `C.red`; a def there can clash with what `structure` defined;
a type declared in a namespace is unknown after its `end`.  nano takes only namespaces named like `N1` (LexSpec.nsName), so the types get such names (`rn`).  See attack.py."""
import re
S = "structure P where\n  x : UInt64\n  y : UInt64\n"; C = "inductive C where\n  | red | green | blue\n  deriving DecidableEq\n"
M = "def m (x9 : List UInt8) : List UInt8 := put [] (g (rd x9 0) (rd x9 1))\n"
ROOT = {"none": "", "same shape": "def x (p : P) : UInt64 := 77\ndef red : C := .blue\ndef mk (a b : UInt64) : P := P.mk b a\n", "words": "def x : UInt64 := 77\ndef red : UInt64 := 78\ndef mk : UInt64 := 79\n",
        "calls": "def x (a : UInt64) : UInt64 := a + 77\ndef red (a : UInt64) : UInt64 := a + 78\ndef mk (a b : UInt64) : UInt64 := a - b\n"}
E = ["x p", "x", "x a", "x (P.mk a b)", "kd red", "red", "red a", "mk a b", "mk", "kp (mk a b)", "p.x", "P.x p", "kd .red", "kd C.red", "match c with | red => 1 | green => 2 | blue => 3", "match c with | .red => 1 | _ => 2", "match a with | red => red | _ => 1",
     "match a with | 3 => 1 | red => red", "match a with | 3 => 1 | x => x", "let x := a; x + 1", "let red := a; red + 1", "let (x, y) := (a, b); x - y", "match p with | ⟨x, y⟩ => x - y", "match p with | ⟨red, mk⟩ => red - mk", "let y := 5; y + x", "x + y", "if c == red then 1 else 2", "f9 a", "P.f9 a", "C.f9 a", "f8 p", "p.f8", "kp { x := a, y := b }", "kp ⟨a, b⟩",
     "kp { p with x := b }", "let x := b; kp { p with x := x }", "let x := b; p.x + x", "if t then 1 else 2", "true", "ofNat 1", "ctorIdx c", "toCtorIdx c", "rec", "casesOn", "kp default", "a", "kd (red)", "a |> x", "p |> x", "x <| p"]
DEFS = ["x", "y", "mk", "red", "green", "rec", "recOn", "casesOn", "ctorIdx", "toCtorIdx", "noConfusion", "noConfusionType", "ofNat", "ctorElim", "ctorElimType", "ofNat_ctorIdx", "sizeOf_spec", "eta", "ext", "injEq", "instDecidableEqC", "f", "P", "C", "main", "ndrec", "ndrecOn", "below", "brecOn", "toP", "_sizeOf_1", "_sizeOf_inst", "instRepr", "decEq", "beq"]
def ideas():
    H = "def kd (c : C) : UInt64 := match c with | .red => 1 | .green => 2 | .blue => 3\ndef kp (p : P) : UInt64 := p.x * 3 + p.y\n"
    G = lambda e: f"def h (p : P) (c : C) (t : Bool) (a b : UInt64) : UInt64 := {e}\n"; CALL = "def g (a b : UInt64) : UInt64 := h ⟨b, a⟩ .green (a < b) a b\n"
    I = {"inside the type's namespace": [], "open the type": [], "defs in the type's namespace": [], "types in a namespace": [], "the type's name again": []}
    for rn, r in ROOT.items():
        for e in E:
            for ns in ("P", "C"):
                pre = S + C + H + r; f9 = "def f9 (a : UInt64) : UInt64 := a + 9\ndef f8 (p : P) : UInt64 := p.x + 8\n"
                I["inside the type's namespace"] += [(f"{ns} {rn} {e}", pre + f"namespace {ns}\n" + f9 + G(e) + CALL + f"end {ns}\n" + M.replace("(g ", f"({ns}.g ")), (f"{ns} {rn} {e} m inside", pre + f"namespace {ns}\n" + f9 + G(e) + CALL + M + f"end {ns}\n"),
                    (f"{ns} {rn} {e} root after", S + C + H + f"namespace {ns}\n" + f9 + r + f"end {ns}\n" + G(e) + CALL + M), (f"{ns} {rn} {e} nested", pre + f"namespace N\nnamespace {ns}\n" + f9 + G(e) + CALL + M + f"end {ns}\nend N\n"), (f"{ns} {rn} {e} all inside N", "namespace N\n" + pre + f"namespace {ns}\n" + f9 + G(e) + CALL + M + f"end {ns}\nend N\n")]
                I["open the type"] += [(f"{ns} {rn} {e}", pre + f9 + f"open {ns}\n" + G(e) + CALL + M), (f"{ns} {rn} {e} open in", pre + f9 + f"open {ns} in\n" + G(e) + CALL + M), (f"{ns} {rn} {e} section", pre + f9 + f"section\nopen {ns}\n" + G(e) + CALL + "end\n" + M)]
    for d in DEFS:
        for ns, decl in (("P", S), ("C", C), ("C", C.replace("DecidableEq", "BEq")), ("C", C.replace("\n  deriving DecidableEq", "")), ("P", S + "  deriving BEq\n"), ("P", S + "  deriving DecidableEq\n")):
            for b in (f"def {d} (a : UInt64) : UInt64 := a + 5\n", f"def {d} : UInt64 := 5\n", f"structure {d} where\n  q : UInt64\n", f"inductive {d} where\n  | q | s\n"):
                rest = "def g (a b : UInt64) : UInt64 := a - b\n" + M
                I["defs in the type's namespace"] += [(f"{ns} {d} after", decl + f"namespace {ns}\n{b}end {ns}\n" + rest), (f"{ns} {d} before", f"namespace {ns}\n{b}end {ns}\n" + decl + rest), (f"{ns} {d} in N", f"namespace N\n{decl}namespace {ns}\n{b}{rest}end {ns}\nend N\n")]
    for u in ("P", "N.P", "Q", "N.C", "C"):
        v = "a" if u.endswith("Q") else "p.x + p.y" if u.endswith("P") else "match p with | .red => a | _ => 7"
        for shape in ("namespace N\n{D}end N\n{U}", "section\n{D}end\n{U}", "namespace N\n{D}{U}end N\n", "namespace N\n{D}end N\nnamespace N\n{U}end N\n", "namespace N\n{D}end N\nopen N\n{U}", "namespace N\n{D}end N\nnamespace K\n{U}end K\n", "namespace N\n{D}end N\n{D}{U}", "{D}namespace N\n{D}{U}end N\n", "{D}namespace N\n{D2}{U}end N\n", "{D}namespace N\n{D2}end N\n{U}", "namespace N\n{D2}end N\n{D}{U}"):
            for call in ("⟨a, b⟩", ".red", "{ x := a, y := b }", "P.mk a b", "N.P.mk a b", "C.red", "N.C.red"):
                U = f"def h (p : {u}) (a : UInt64) : UInt64 := {v}\ndef g (a b : UInt64) : UInt64 := h {'(' + call + ')' if ' ' in call and call[0] not in '⟨{' else call} b\n" + M
                I["types in a namespace"].append((f"{u} {shape[:40]!r} {call}", shape.replace("{D2}", "structure P where\n  y : UInt64\n  x : UInt64\ninductive C where\n  | green | red\n  deriving DecidableEq\n").replace("{D}", S + C).replace("{U}", U)))
    for ns in ("P", "C", "x", "red", "g", "m", "Bool", "UInt64"):
        for b in ("def g (a b : UInt64) : UInt64 := a - b\n", "def g (a b : UInt64) : UInt64 := let p : P := ⟨a, b⟩; p.x - p.y\n", "def g (a b : UInt64) : UInt64 := let c : C := if a < b then .red else .blue; match c with | .red => 1 | _ => 2\n", "def g (a b : UInt64) : UInt64 := let p := P.mk a b; p.x - p.y\n", "def g (a b : UInt64) : UInt64 := let c := C.red; if c == C.red then a else b\n", "def g (a b : UInt64) : UInt64 := let t : Bool := a < b; if t || true then 1 else 2\n"):
            I["the type's name again"] += [(f"{ns} {b[36:60]}", S + C + f"namespace {ns}\n{b}{M}end {ns}\n"), (f"{ns} {b[36:60]} around", f"namespace {ns}\n{S}{C}{b}{M}end {ns}\n"), (f"{ns} {b[36:60]} empty", S + C + f"namespace {ns}\nend {ns}\n{b}{M}"), (f"{ns} {b[36:60]} twice", f"namespace {ns}\n{S}{C}namespace {ns}\n{b}{M}end {ns}\nend {ns}\n")]
    rn = lambda s: re.sub(r"\b[PCNKQ]\b", lambda k: k[0] + "1", s)   # P1, C1, N1, K1, Q1
    return {k: [(rn(n), rn(p)) for n, p in l] for k, l in I.items()}
