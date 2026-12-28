"""kinds4.py : the types stage has ONE code for every type without a structure (UInt64, Nat, Buf, List UInt8, tuples).  So: a value of each of these types in every place that wants a UInt64 (or another
one), the result used and NOT used.  And the late types of elab3.py inside equations, loop clauses and `fun`.  See attack.py."""
import os
import importlib.util
_s = importlib.util.spec_from_file_location("elab3", os.path.dirname(os.path.abspath(__file__)) + "/elab3.py"); E3 = importlib.util.module_from_spec(_s); _s.loader.exec_module(E3)
P = "structure P where\n  x : UInt64\n  y : UInt64\nstructure O where\n  v : UInt64\nstructure W where\n  p : P\n  z : UInt64\nstructure V where\n  z : UInt64\n  p : P\n"; C = "inductive C where\n  | red | green\n  deriving DecidableEq\nstructure K where\n  c : C\n  t : Bool\n"
F = "def f (a : UInt64) : P := ⟨a, a + 1⟩\ndef kp (p : P) : UInt64 := p.x\ndef two (a : UInt64) : UInt64 × UInt64 := (a, a)\ndef k1 (a : UInt64) : UInt64 := a\n"
VAL = {"UInt64": "a", "Buf": "bnew", "Buf var": "u", "Buf call": "(bpush u a)", "List": "xs", "[]": "[]", "put": "(put xs a)", "Nat var": "n", "Nat len'": "(len' xs)", "Nat let": "i", "Nat let -": "(i - 5)", "tuple": "(a, b)", "tuple call": "(two a)", "tuple var": "w", "structure": "q", "one-field structure": "o", "enum": "C.red", "Bool": "true", "Bool expr": "(a == b)", "Prop": "(a < b)", "def without arguments": "k1", "literal": "5", "literals": "(5, 6)", "if Buf": "(if a < 3 then u else bnew)", "let Buf": "(let r := bnew; r)", "if tuple": "(if a < 3 then (a, b) else (b, a))", "len xs": "(len xs)", "bget": "(bget u 0)", "size": "(bsize u)"}
PL = {"mk 1": "let s := P.mk V a; ", "mk 2": "let s := P.mk a V; ", "mk one field": "let s := O.mk V; ", "⟨⟩ 1": "let s : P := ⟨V, a⟩; ", "⟨⟩ 2": "let s : P := ⟨a, V⟩; ", "⟨⟩ one field": "let s : O := ⟨V⟩; ", "{} 1": "let s : P := { x := V, y := a }; ", "{} 2": "let s : P := { x := a, y := V }; ", "with": "let s : P := { q with y := V }; ",
      "nested": "let s : W := ⟨⟨V, a⟩, b⟩; ", "nested 2": "let s : V0 := ⟨b, ⟨a, V⟩⟩; ", "structure field": "let s : W := ⟨V, b⟩; ", "structure field last": "let s : V0 := ⟨b, V⟩; ", "in an if": "let s := if a < 3 then P.mk V a else P.mk V b; ", "in an if, one": "let s := if a < 3 then P.mk V a else q; ", "argument": "let s := kp ⟨V, a⟩; ", "argument mk": "let s := kp (P.mk a V); ",
      "typed let": "let s : UInt64 := V; ", "typed let P": "let s : P := V; ", "typed let enum": "let s : C := V; ", "typed let Bool": "let s : Bool := V; ", "enum field": "let s : K := ⟨V, true⟩; ", "Bool field": "let s : K := ⟨.red, V⟩; ", "==": "let s := if V == a then 1 else 2; ", "== left": "let s := if a == V then 1 else 2; ", "== self": "let s := if V == V then 1 else 2; ", "== enum": "let s := if C.red == V then 1 else 2; ", "if": "let s := if V then 1 else 2; ", "branches": "let s := if a < 3 then V else a; ", "match arms": "let s := match a with | 3 => V | _ => a; ", "enum arms": "let s := match C.red with | .red => V | .green => a; ", "enum arms 2": "let s := match C.green with | .red => a | .green => V; ", "scrutinee": "let s := match V with | .red => 1 | .green => 2; ", "scrutinee Bool": "let s := match V with | true => 1 | false => 2; ", "scrutinee number": "let s := match V with | 3 => 1 | _ => 2; ", "let pair": "let (s, s2) := V; "}
USE = {"unused": "b", "x": "s.x + b", "used": "k1 s", "copy": "let s3 := s; b"}
SH = {"pattern": "match q with | ⟨s, s2⟩ => ", "pattern of": "let s : P := ⟨V, a⟩; match s with | ⟨s3, s4⟩ => ", "pattern of mk": "match P.mk V a with | ⟨s, s4⟩ => ", ".1": "let s : P := ⟨V, a⟩; let s3 := s.1; ", "().x": "let s := (P.mk V a).x; ", "().x f": "let s := (f V).x; "}
M = "\ndef m (x : List UInt8) : List UInt8 := put [] (g x (rd x 0) (rd x 1))\n"
def prog(b, body): return P + (C if b else "") + F + "def h : Nat → List UInt8 → Buf → P → O → UInt64 × UInt64 → UInt64 → UInt64 → UInt64\n  | 0, xs, u, q, o, w, a, b => let i := 3; " + body + "\n  | n + 1, xs, u, q, o, w, a, b => let i := 3; " + body + "\ndef g (xs : List UInt8) (a b : UInt64) : UInt64 := h 1 xs bnew (f a) (O.mk b) (a, b) a b" + M
def ideas():
    I = {"kinds": [], "kinds, short forms": []}
    for pn, p in PL.items():
        for vn, v in VAL.items():
            if vn == "Nat var": continue
            for un, u in USE.items():
                t = p.replace("V0", "\0").replace("V", v).replace("\0", "V") + u; I["kinds"].append((f"{pn}, {vn}, {un}", prog(any(w in t for w in ("C.", "K ", "true", ".red", "Bool")), t)))
        for un, u in USE.items():
            t = p.replace("V0", "\0").replace("V", "n").replace("\0", "V") + u; c = any(w in t for w in ("C.", "K ", "true", ".red", "Bool")); s = prog(c, t); I["kinds"].append((f"{pn}, Nat var, {un}", s.replace("a, b => let i := 3; " + t, "a, b => b", 1)))
    for pn, p in SH.items():
        for vn, v in VAL.items():
            if vn != "Nat var" and "C." not in v and "true" not in v:
                for un, u in (("unused", "b"), ("used", "k1 s"), ("x", "s.x")): I["kinds, short forms"].append((f"{pn}, {vn}, {un}", prog(False, p.replace("V", v) + u)))
    # the grids of elab3.py in other contexts: the values come from `let`s, because such a def has no parameter of the new types
    A = E3.S + E3.C + E3.R + E3.F; LT = "let c := kc a; let t := kb b; let p := f b; let r := R.mk c t p a; "; L2 = "let p := f b; "; n = int(os.environ.get("EVERY", 7))
    CX = {"equations": "def h : UInt64 → UInt64 → UInt64\n  | a, b => {}\ndef g (a b : UInt64) : UInt64 := h a b", "fun": "def h : UInt64 → UInt64 → UInt64 := fun a b => {}\ndef g (a b : UInt64) : UInt64 := h a b", "loop zero": "def h : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, b => {}\n  | n + 1, a, b => h n (a + 1) b\ndef g (a b : UInt64) : UInt64 := h 2 a b",
          "loop step": "def h : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, b => a\n  | n + 1, a, b => {}\ndef g (a b : UInt64) : UInt64 := h 2 a b", "counter": "def h (n : Nat) (a b : UInt64) : UInt64 := match n with | 0 => a | k + 1 => {}\ndef g (a b : UInt64) : UInt64 := h 2 a b", "match arm": "def g (a b : UInt64) : UInt64 := match a with | 77 => 1 | _ => {}", "equations, number": "def h : UInt64 → UInt64\n  | 77 => 1\n  | a => let b := a; {}\ndef g (a b : UInt64) : UInt64 := h a", "if": "def g (a b : UInt64) : UInt64 := if a == 77 then 1 else {}", "in a let value": "def g (a b : UInt64) : UInt64 := let res := ({}); res", "in a typed let": "def g (a b : UInt64) : UInt64 := let res : UInt64 := {}; res", "argument": "def g (a b : UInt64) : UInt64 := kp (f ({}))"}
    for cx, t in CX.items():
        o = []
        for T, vs, us, pre, lt in (("UInt64", E3.V_U, E3.USE_U, A, LT), ("C", E3.V_C, E3.USE_C, A, LT), ("Bool", E3.V_T, E3.USE_T, A, LT), ("P", E3.V_P, E3.USE_P, E3.S + E3.SP, L2), ("P", E3.V_P, E3.SHORT, E3.S + E3.SP, L2)):
            for l in ("let z := V; U", "let z : T := V; U"):
                for v_ in vs:
                    for u in us:
                        b = l.replace("T", T).replace("V", f"({v_})" if v_.startswith("match") else v_).replace("U", u); o.append((f"{l} V={v_} U={u}", pre + t.replace("{}", lt + b) + E3.M))
        I["late types in: " + cx] = o[len(cx) % n::n]
    return I
