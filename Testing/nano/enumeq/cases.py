#!/usr/bin/env python3
"""cases.py CHECK DIR : programs with `==` on enums and `deriving`, one per rule and trap (Testing/notes/ENUM_DESIGN.md), nano's front end against Lean.  ACC: both accept, same results.  REJ: nano refuses; 1: Lean
accepts (nano is stricter on purpose), 0: Lean refuses too.  Exit 1 when a verdict differs from the one written here."""
import os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/../enumnative"]
import both
M = "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
G = lambda b, r="UInt64": f"def g (a b : UInt64) : {r} := {b}\n"
F = "def F (y : UInt64) : C := if y % 3 == 0 then .red else if y % 3 == 1 then .green else .blue\n"
I = lambda d, c="red | green | blue": f"inductive C where\n  | {c}\n{d}\n"
DE, BE = "  deriving DecidableEq", "  deriving BEq"
e = lambda b, d=DE: I(d) + F + G(b) + M
b_ = lambda b: e(b, BE)
u = "if F a == F b then 1 else 2"
S = "structure S where\n  x : UInt64\n  c : C\n"
ACC = {
 "== dec": e(u), "== beq": b_(u), "!= dec": e("if F a != F b then 1 else 2"), "!= beq": b_("if F a != F b then 1 else 2"), "= dec": e("if F a = F b then 1 else 2"), "≠ dec": e("if F a ≠ F b then 1 else 2"),
 "== ctor": e("if F a == .red then 1 else 2"), "== C.ctor": e("if F a == C.green then 1 else 2"), "= ctor": e("if F a = .blue then 1 else 2"), "≠ ctor": e("if F a ≠ .blue then 1 else 2"), "C.ctor ==": e("if C.red == F a then 1 else 2"),
 "both": e(u, "  deriving BEq, DecidableEq"), "both 2": e("if F a = F b then 1 else 2", "  deriving DecidableEq, BEq"), "Repr": e(u, "  deriving Repr, DecidableEq"), "Repr BEq Inhabited": e(u, "  deriving Repr, BEq, Inhabited"), "twice": e(u, "  deriving DecidableEq, DecidableEq"),
 "Repr only, no ==": e("match F a with | .red => a | _ => b", "  deriving Repr"), "Inhabited only": e("match F a with | .red => a | _ => b", "  deriving Inhabited"),
 "column 0": e(u, "deriving DecidableEq"), "next line": e(u, "  deriving\n    DecidableEq"), "lines": e(u, "  deriving Repr,\n    DecidableEq,\n    Inhabited"), "same line": "inductive C where | red | green | blue deriving DecidableEq\n" + F + G(u) + M, "comment": e(u, "  -- the classes\n  deriving /- two -/ DecidableEq"),
 "def after, same line": I("  deriving DecidableEq def h (a : UInt64) : UInt64 := a + 1") + F + G("if F (h a) == F b then 1 else 2") + M,
 "and": e("if F a == .red && b < 3 then 1 else 2"), "or": e("if F a == .red || F b == .red then 1 else 2"), "and prop": e("if F a = .red ∧ b < 3 then 1 else 2"), "not": e("if !(F a == .red) then 1 else 2"), "chain": e("if F a == .red then 1 else if F a == .green then 2 else 3"),
 "let Bool": e("let p : Bool := F a == .red; if p then 1 else 2"), "let untyped": e("let p := F a == .red; if p then 1 else 2"), "param": I(DE) + F + "def h (c d : C) : UInt64 := if c == d then 1 else 2\n" + G("h (F a) (F b)") + M, "Bool result": I(DE) + F + "def same (c d : C) : Bool := c == d\n" + G("if same (F a) (F b) then 1 else 2") + M,
 "Bool arg": I(DE) + F + "def sh (p : Bool) : UInt64 := if p then 1 else 2\n" + G("sh (F a == F b) + sh (F a != .red) * 10") + M, "typed let ctor": e("let c : C := .red; if F a == c then 1 else 2"), "untyped let": e("let c := F a; if c == .red then 1 else 2"), "let C.red": e("let c := C.red; if c == F a then 1 else 2"),
 "in arm": e("match F a with | .red => if F b == .red then 1 else 2 | _ => 3"), "field": I(DE) + S + F + G("let p : S := ⟨a, F b⟩; if p.c == .red then p.x else 9") + M, "loop": I(DE) + F + "def l : Nat → UInt64 → UInt64\n  | 0, s => s\n  | k + 1, s => if F s == .red then l k (s + 1) else l k (s * 2)\n" + G("l 6 a + l 3 b") + M,
 "two enums": I(DE) + "inductive D where | on | off deriving BEq\n" + F + "def O (y : UInt64) : D := if y < 3 then .on else .off\n" + G("if F a == .red && O b == .on then 1 else 2") + M, "Bool == still": I("") + F + G("let p : Bool := a < b; let q : Bool := b < 5; if p == q then 1 else 2") + M,
 "match and ==": e("let k : UInt64 := match F a with | .red => 1 | _ => 2; if F a == F b then k + 10 else k"), "arg": e("if F (a + 1) == F (b * 2) then 1 else 2"), "one constructor": "inductive C where | red deriving DecidableEq\ndef F (y : UInt64) : C := .red\n" + G(u) + M,
}
REJ = {  # (does Lean accept it, the program)
 "no deriving ==": (0, e(u, "")), "no deriving !=": (0, e("if F a != F b then 1 else 2", "")), "no deriving =": (0, e("if F a = F b then 1 else 2", "")), "Repr only ==": (0, e(u, "  deriving Repr")), "Inhabited only ==": (0, e(u, "  deriving Inhabited")),
 "BEq =": (0, b_("if F a = F b then 1 else 2")), "BEq ≠": (0, b_("if F a ≠ F b then 1 else 2")), "BEq, = on numbers": (1, b_("if a = b then 1 else if F a == F b then 2 else 3")), "BEq, own BEq row, other enum DecidableEq, =": (1, I(DE) + "inductive D where | on | off deriving BEq\n" + F + G("if F a = F b then 1 else 2") + M),
 "<": (0, e("if F a < F b then 1 else 2")), "≤": (0, e("if F a ≤ F b then 1 else 2")), "+": (0, e("F a + F b")), "== number": (0, e("if F a == 0 then 1 else 2")), "number ==": (0, e("if a == F b then 1 else 2")), "== other enum": (0, I(DE) + "inductive D where | red | off deriving DecidableEq\n" + F + "def O (y : UInt64) : D := if y < 3 then .red else .off\n" + G("if F a == O b then 1 else 2") + M),
 "== other's ctor": (0, I(DE) + "inductive D where | on | off deriving DecidableEq\n" + F + G("if F a == .on then 1 else 2") + M), "ctor == ctor": (0, e("if .red == .red then 1 else 2")), ".ctor ==": (1, e("if .red == F a then 1 else 2")),
 "ctor ofNat": (0, I(DE, "ofNat | x") + G("a") + M), "ctor ofNat_ctorIdx": (0, I(DE, "ofNat_ctorIdx | x") + G("a") + M), "ctor ofNat BEq": (1, I(BE, "ofNat | x") + G("a") + M),
 "struct deriving": (1, "structure S where\n  x : UInt64\n  y : UInt64\n  deriving DecidableEq\n" + G("a") + M), "def deriving": (0, "def h (a : UInt64) : UInt64 := a\nderiving DecidableEq\n" + G("a") + M), "deriving alone": (0, I("  deriving") + G("a") + M), "trailing comma": (0, I("  deriving DecidableEq,") + G("a") + M), "no comma": (0, I("  deriving DecidableEq BEq") + G("a") + M),
 "other class": (1, I("  deriving DecidableEq, Hashable") + F + G(u) + M), "Ord": (1, I("  deriving Ord") + G("a") + M), "unknown class": (0, I("  deriving Foo") + G("a") + M), "number": (0, I("  deriving 3") + G("a") + M), "deriving twice": (0, I("  deriving BEq deriving Repr") + G("a") + M), "deriving first": (0, "inductive C deriving BEq where | red | green\n" + G("a") + M),
 "deriving as a name": (0, G("let deriving := a; b") + M), "BEq as a name": (1, G("let BEq := a; b") + M), "Repr def": (1, "def Repr (a : UInt64) : UInt64 := a\n" + G("Repr a") + M), "Repr param": (1, "def h (Repr : UInt64) : UInt64 := Repr\n" + G("h a") + M),
 "own Repr": (0, "inductive Repr where | a1 | b1\n" + e(u, "  deriving Repr, DecidableEq")), "own BEq": (0, "structure BEq where\n  x : UInt64\n  y : UInt64\n" + e(u, BE)), "== as number": (0, e("(F a == F b) + 1")), "deriving instance": (1, I("") + "deriving instance DecidableEq for C\n" + F + G(u) + M),
 "inductive Bool deriving": (1, "inductive Bool where | f | t deriving DecidableEq\n" + G("a") + M),
}
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3]); N = [("ACC", k, 1, t) for k, t in ACC.items()] + [("REJ", k, l, t) for k, (l, t) in REJ.items()]
    R = both.run(CH, W, [t for *_, t in N]); bad = 0
    for (kind, k, want, t), (l, v) in zip(N, R):
        n = v.startswith("ok"); same = not n or l == v[5:]
        if n != (kind == "ACC") or (l is not None) != bool(want) or not same:
            bad += 1; print(f"  {kind} {k}: Lean {'accepts' if l is not None else 'refuses'} (written: {'accepts' if want else 'refuses'}), nano {v[:60]}{'' if same else '  WRONG ACCEPT' if l is None else f'  WRONG VALUE, Lean {l}'}")
    print(f"enumeq/cases: {len(ACC)} accepted, {len(REJ)} refused, {bad} differ"); sys.exit(1 if bad else 0)
