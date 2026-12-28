#!/usr/bin/env python3
"""cases.py CHECK DIR : programs with `Bool`, one per rule and trap (Testing/notes/BOOL_DESIGN.md), nano's front end against Lean.  ACC: both accept, same results.  REJ: nano refuses; 1: Lean accepts (nano is
stricter on purpose), 0: Lean refuses too.  Exit 1 when a verdict differs from the one written here."""
import os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/../enumnative"]
import both
M = "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
G = lambda b, r="UInt64": f"def g (a b : UInt64) : {r} := {b}\n"
e = lambda b: G(b) + M
P = "def even (y : UInt64) : Bool := y % 2 == 0\ndef sh (p : Bool) : UInt64 := if p then 1 else 2\n"
p = lambda b: P + G(b) + M
S = "structure S where\n  x : UInt64\n  f : Bool\n"
LEAP = "def leap (y : UInt64) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0\n"
ACC = {
 # the coordinator's programs in UInt64
 "leap": LEAP + "def days (y m : UInt64) : UInt64 :=\n  match m with\n  | 2 => if leap y then 29 else 28\n  | 4 | 6 | 9 | 11 => 30\n  | _ => 31\n" + G("days (a * 100 + 1900) 2 + days (1996 + b) 2 * 100 + days b a * 10000") + M,
 "isPrime": "def divides (d n : UInt64) : Bool := n % d == 0\ndef isPrimeFrom : Nat → UInt64 → UInt64 → Bool\n  | 0, _, _ => true\n  | fuel + 1, d, n => if d * d > n then true else if divides d n then false else isPrimeFrom fuel (d + 1) n\n"
   "def isPrime (n : UInt64) : Bool := n ≥ 2 && isPrimeFrom 20 2 n\ndef sh (p : Bool) : UInt64 := if p then 1 else 0\n" + G("sh (isPrime a) + sh (isPrime 97) * 10 + sh (isPrime 91) * 100 + sh (isPrime b) * 1000") + M,
 "isTriangle": "def tri (n : UInt64) : UInt64 := n * (n + 1) / 2\ndef anyT : Nat → UInt64 → UInt64 → Bool\n  | 0, _, _ => false\n  | f + 1, k, n => tri k == n || anyT f (k + 1) n\ndef isTriangle (n : UInt64) : Bool := anyT 30 0 n\n"
   "def sh (p : Bool) : UInt64 := if p then 1 else 0\n" + G("sh (isTriangle a) + sh (isTriangle 15) * 10 + sh (isTriangle b) * 100") + M,
 "all": "def allLt : Nat → UInt64 → UInt64 → Bool\n  | 0, _, _ => true\n  | f + 1, k, n => k * k < n && allLt f (k + 1) n\n" + G("if allLt 5 a 30 then 1 else 2") + M,
 "clamp": e("let small : Bool := a < b; if small then b - a else a - b"),
 # results, parameters, conditions
 "if p": p("if even a then 1 else 2"), "if not": p("if !even a then 1 else 2"), "if and": p("if even a && b < 3 then 1 else 2"), "if or": p("if b < 3 || even a then 1 else 2"), "if both": p("if even a && even b then 1 else 2"), "if paren": p("if (even a || even b) && a < b then 1 else 2"),
 "if true": e("if true then a else b"), "if false": e("if false then a else b"), "== true": p("if even a == true then 1 else 2"), "== false": p("if even a == false then 1 else 2"), "== two": p("if even a == even b then 1 else 2"), "!= two": p("if even a != even b then 1 else 2"),
 "arg lit": p("sh true + sh false * 10"), "arg cmp": p("sh (a < b) + sh (a == b) * 10 + sh (a ≤ b) * 100"), "arg and": p("sh (a < b && even a)"), "arg not": p("sh (!even a)"), "arg if": p("sh (if a < 3 then true else even b)"), "arg call": p("sh (even (a + b))"), "arg prop and": p("sh (a < b ∧ b < 9)"),
 "typed let": p("let p : Bool := a < b; if p then 1 else 2"), "typed let lit": p("let p : Bool := true; let q : Bool := !p; sh q"), "typed let prop": p("let p : Bool := a = b ∨ a > 3; sh p"), "untyped let": p("let p := a == b; sh p"), "untyped let and": p("let p := a == b || even a; sh p"),
 "result not": "def g0 (a : UInt64) : Bool := !(a == 3)\n" + G("if g0 a then 1 else 2") + M, "result prop": "def g0 (a : UInt64) : Bool := a ≠ 3\n" + G("if g0 a then 1 else 2") + M, "result if": "def g0 (a : UInt64) : Bool := if a < 3 then a == 1 else a < 9\n" + G("if g0 a then 1 else 2") + M,
 "result match": "def g0 (a : UInt64) : Bool := match a with | 0 => true | 1 => a < 5 | _ => false\n" + G("if g0 a then 1 else 2") + M, "result let": "def g0 (a : UInt64) : Bool := let k := a + 1; k < 3 || k == 9\n" + G("if g0 a then 1 else 2") + M,
 "two results": "def g0 (a : UInt64) : UInt64 × UInt64 := (if a < 3 then 1 else 0, a)\n" + G("let (x, y) := g0 a; x + y") + M,
 "match p": p("match even a with | true => 1 | false => 2"), "match _": p("match even a with | true => b | _ => 2"), "match cmp": p("let p : Bool := a < b; match p with | true => 1 | false => 2"),
 "match paren": p("match (even a) with | true => 1 | false => 2"), "param match": "def h (p q : Bool) : UInt64 := match p with | true => if q then 1 else 2 | false => if q then 3 else 4\n" + G("h (a < b) (b < 3)") + M,
 "shadow": p("let p : Bool := a < 3; let p : Bool := b < 3; sh p"), "xor by !=": p("let p : Bool := even a != even b; sh p"), "chain": p("sh (even a && even b && a < 9 && !(b == 3))"), "or call last": p("sh (a < 3 || b < 2 || even (a + b))"),
 "loop param": "def l : Nat → Bool → UInt64 → UInt64\n  | 0, p, s => if p then s else s + 100\n  | k + 1, p, s => l k (!p) (s * 3 + 1)\n" + G("l 5 (a < b) b") + M, "counter": "def l (n : Nat) (p : Bool) (s : UInt64) : UInt64 := match n with\n  | 0 => if p then s else 0\n  | k + 1 => l k (s < 50) (s * 2 + 1)\n" + G("l 6 true a + l 3 false b") + M,
 "field": S + G("let p : S := ⟨a, b < 3⟩; if p.f then p.x else 9") + M, "field lit": S + G("let p : S := { x := a, f := true }; if p.f then p.x else 9") + M, "field with": S + G("let p : S := ⟨a, true⟩; let q : S := { p with f := a < 3 }; if q.f then q.x else 9") + M,
 "field prop": S + G("let p : S := ⟨a, a = 3⟩; if p.f then p.x else 9") + M, "struct result": S + "def k (a : UInt64) : S := ⟨a + 1, a > 2⟩\n" + G("let q := k a; if q.f && b < 5 then q.x else 9") + M,
 "with enum": "inductive C where\n  | red | green\ndef F (y : UInt64) : C := if y < 3 then .red else .green\ndef isRed (c : C) : Bool := match c with | .red => true | .green => false\n" + G("if isRed (F a) then 1 else 2") + M,
 "pipe": p("a |> even |> sh"), "dollar": p("sh $ even $ a + b"), "newline": "def g0 (a b : UInt64) : Bool :=\n  let k := a + 1\n  if k < b then\n    true\n  else\n    k == 9 ||\n      b < 4\n" + G("if g0 a b then 1 else 2") + M,
 "names true1": e("let true1 := a; let falsey := b; true1 + falsey"), "enum truth": "inductive T where\n  | truth | lie\n" + G("let t : T := if a < 3 then .truth else .lie; match t with | .truth => 1 | .lie => 2") + M, "let _": p("let _ := a; if even b then 1 else 2"), "let (_, x)": p("let (_, x) := (a, b); if even x then x else 9"), "param _": P + "def h (_ : UInt64) (p : Bool) : UInt64 := if p then 1 else 2\n" + G("h a (b < 3)") + M, "let _ Bool": p("let _ : Bool := even a; b"), "comment Bool": "-- true false Bool\n" + e("a /- Bool true -/ + b"),
}
REJ = {  # (does Lean accept it, the program)
 "own Bool": (1, "inductive Bool where\n  | f | t\n" + e("a")), "own Bool used": (1, "inductive Bool where\n  | f | t\ndef h (p : Bool) : UInt64 := match p with | .f => 1 | .t => 2\n" + G("h .f") + M), "struct Bool": (1, "structure Bool where\n  x : UInt64\n" + e("a")), "def Bool": (1, "def Bool (y : UInt64) : UInt64 := y\n" + e("a")),
 "field named Bool": (1, "structure T where\n  Bool : UInt64\n  y : UInt64\n" + e("a")), "field Bool hides": (0, "structure T where\n  Bool : UInt64\n  y : Bool\n" + e("a")),
 "own Bool, literal": (0, "inductive Bool where\n  | f | t\ndef h (p : Bool) : UInt64 := 1\n" + G("h true") + M),
 "def true": (1, "def true (y : UInt64) : UInt64 := y\n" + e("a")), "let true": (1, e("let true := a; b")), "let Bool": (1, e("let Bool := a; Bool + b")), "param Bool": (1, "def h (Bool : UInt64) : UInt64 := Bool\n" + G("h a") + M), "param false": (1, "def h (false : UInt64) : UInt64 := false\n" + G("h a") + M),
 "tuple true": (0, e("let (true, x) := (a, b); x")), "match var Bool": (1, e("match a with | 0 => 1 | Bool => Bool")), "match true on number": (0, e("match a with | true => 1 | _ => 2")), "ctor true": (1, "inductive T where\n  | true | f\n" + e("a")), "field true": (1, "structure T where\n  true : UInt64\n  y : UInt64\n" + e("a")),
 "Bool.true": (1, p("sh Bool.true")), ".false": (1, p("sh .false")), "fun": (1, "def even : UInt64 → Bool := fun y => y % 2 == 0\n" + G("if even a then 1 else 2") + M), "prop let in if": (1, e("let small := a < b; if small then b - a else a - b")),
 "number for Bool": (0, p("sh 1")), "number var for Bool": (0, p("sh a")), "Bool for number": (0, p("even a + 1")), "Bool result number": (0, P + G("even a") + M), "Bool arg number": (0, p("even (even a)")), "cmp for number": (0, e("(a < b) + 1")), "branches": (0, p("sh (if a < 3 then true else 1)")), "branches 2": (0, e("if a < 3 then true else 1")),
 "if number": (0, e("if a then 1 else 2")), "if number and": (0, e("if a && b < 2 then 1 else 2")), "not number": (0, e("if !a then 1 else 2")), "number == Bool": (0, p("if a == even b then 1 else 2")), "Bool == number": (0, p("if even a == 1 then 1 else 2")), "Bool < Bool": (1, p("if even a < even b then 1 else 2")), "Bool + Bool": (0, p("sh (even a + even b)")),
 "prop untyped let": (1, p("let p := a < b; sh p")), "prop untyped let used": (1, p("let p := a < b; if p then 1 else 2")), "prop untyped let 2": (1, p("let p := a = b; sh p")), "prop match": (0, p("match a < b with | true => 1 | false => 2")), "prop == true": (1, p("if (a < b) == true then 1 else 2")),
 "mixed and": (1, p("if a < b ∧ (even a && b == 2) then 1 else 2")), "missing arm": (0, p("match even a with | true => 1")), "arm twice": (0, p("match even a with | true => 1 | true => 2 | false => 3")), "arm extra": (0, p("match even a with | true => 1 | false => 2 | _ => 3")), "arm number": (0, p("match even a with | 0 => 1 | _ => 2")),
 "true.x": (0, e("true.x")), "Bool.x": (0, p("sh Bool.x")), "true arg": (0, p("sh (true a)")), "Bool value": (0, e("Bool")), "list": (1, "def h (x : List Bool) : UInt64 := 1\n" + e("a")),
 "Bool no arg": (0, P + "def h (p : Bool) (q : Bool) : UInt64 := 1\n" + G("h (a < b)") + M), "col": (0, "def g0 (a : UInt64) : Bool :=\n  let k := a\n   true\n" + e("a")), "col ok def": (0, "def g0 (a : UInt64) : Bool :=\ntrue true\n" + e("a")),
}
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3]); N = [("ACC", k, 1, t) for k, t in ACC.items()] + [("REJ", k, l, t) for k, (l, t) in REJ.items()]
    R = both.run(CH, W, [t for *_, t in N]); bad = 0
    for (kind, k, want, t), (l, v) in zip(N, R):
        n = v.startswith("ok"); same = not n or l == v[5:]
        if n != (kind == "ACC") or (l is not None) != bool(want) or not same:
            bad += 1; print(f"  {kind} {k}: Lean {'accepts' if l is not None else 'refuses'} (written: {'accepts' if want else 'refuses'}), nano {v[:60]}{'' if same else '  WRONG ACCEPT' if l is None else f'  WRONG VALUE, Lean {l}'}")
    print(f"boolnative/cases: {len(ACC)} accepted, {len(REJ)} refused, {bad} differ"); sys.exit(1 if bad else 0)
