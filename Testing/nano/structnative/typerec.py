"""typerec.py: the type records (Nano/Expr/TypeRec.lean, Testing/notes/TYPE_REC.md) of a few programs, word for word, and programs whose `m` takes or gives a value
of a user's type: nano must refuse them, as no encoding is defined.  Lean accepts most of them; `chk.run` asks it about every program here.  `chk.nano` compares the records of EVERY accepted program of this
folder's tests with its text.  Run build.sh first.  Test glue, proves nothing."""
import os, shutil, chk
P = "structure P where\n  x : UInt64\n  y : UInt64\n"; R = "structure R where\n  p : P\n  z : UInt64\n  q : P\n"; W = "structure W where\n  only : UInt64\n"
M = "def m (i : List UInt8) : List UInt8 := put [] (rd i 0)\n"; F = "def f (p : P) (a : UInt64) : UInt64 := p.x + a\n"
U = "UInt64"; p = f"({U} × {U})"
REC = {"none": (M, ""), "one": (P + M, f"P | x:{U} y:{U} | {p} | undefined\n"), "single": (W + M, f"W | only:{U} | {U} | undefined\n"),
  "nested": (P + "/-- structure Z where -/\n" + F + R + W + M, f"P | x:{U} y:{U} | {p} | undefined\nR | p:P z:{U} q:P | ({p} × ({U} × {p})) | undefined\nW | only:{U} | {U} | undefined\n"),
  "same fields": (P + P.replace("P", "Q") + M, f"P | x:{U} y:{U} | {p} | undefined\nQ | x:{U} y:{U} | {p} | undefined\n"),
  "enum": ("inductive C where\n  | red | green\n" + M, f"C | red green | {U} | undefined\n"), "enum in structure": ("inductive C where | r | g | b deriving BEq, DecidableEq\nstructure Q where\n  c : C\n  x : UInt64\n  ok : Bool\n" + M,
    f"Bool | false true | {U} | undefined\nC | r g b deriving DecidableEq | {U} | undefined\nQ | c:C x:{U} ok:Bool | ({U} × ({U} × {U})) | undefined\n"),
  "BEq": ("inductive C where | r | g deriving BEq, Repr\n" + M, f"C | r g deriving BEq | {U} | undefined\n"), "comparison": ("def h (a : UInt64) : UInt64 := let p := a == 1; if p then 1 else 2\n" + M, f"Bool | false true | {U} | undefined\n"),
  "buffers": ("structure O where\n  buf : Buf\n  n : UInt64\nstructure T where\n  o : List  UInt8\n  out : O\n  b : Buf\nstructure Y where\n  only : Buf\n" + M,
    f"O | buf:Buf n:{U} | (Buf × {U}) | undefined\nT | o:List UInt8 out:O b:Buf | (List UInt8 × ((Buf × {U}) × Buf)) | undefined\nY | only:Buf | Buf | undefined\n"),
  "one line": ("structure V where v : UInt64\n" + M, f"V | v:{U} | {U} | undefined\n")}
o = lambda n, t: f"Option {n} | none some(val:{n}) | ({U} × {t}) | undefined\n"; H = o(U, U) + f"Bool | false true | {U} | undefined\n" + o("Bool", U); SH = "inductive S where\n  | circle (r : UInt64)\n  | rect (w h : UInt64)\n  | dot\n"; T4 = f"({U} × ({U} × ({U} × {U})))"
REC.update({"sum": (SH + M, f"S | circle(r:{U}) rect(w:{U}, h:{U}) dot() | {T4} | undefined\n"),
  "sum of types": (P + "inductive C where | r | g\ninductive E where | a (p q : P) (c : C) | b\n" + M, f"P | x:{U} y:{U} | {p} | undefined\nC | r g | {U} | undefined\nE | a(p:P, q:P, c:C) b() | ({U} × ({p} × ({p} × {U}))) | undefined\n"),
  "option": ("def h (o : Option UInt64) : UInt64 := match o with | none => 0 | some x => x\n" + M, H), "option in types": (P + SH + "structure Q where\n  o : Option P\n  s : Option S\n" + M,
    H + f"P | x:{U} y:{U} | {p} | undefined\n" + o("P", p) + f"S | circle(r:{U}) rect(w:{U}, h:{U}) dot() | {T4} | undefined\n" + o("S", T4) + f"Q | o:Option P s:Option S | (({U} × {p}) × ({U} × {T4})) | undefined\n" + o("Q", f"(({U} × {p}) × ({U} × {T4}))"))})
ZN = "structure ZN where\n  i : Nat\n  u : UInt64\n"; ZJ = "structure ZJ where\n  only : Nat\n"   # fields of type Nat (NAT_STEP3.md, 3c)
REC.update({"nat": (ZN + ZJ + "structure ZT where\n  s : ZN\n  k j : Nat\n  l : ZJ\n".replace("k j : Nat", "k : Nat\n  j : Nat") + M,
  f"ZN | i:Nat u:{U} | (Nat × {U}) | undefined\nZJ | only:Nat | Nat | undefined\nZT | s:ZN k:Nat j:Nat l:ZJ | ((Nat × {U}) × (Nat × (Nat × Nat))) | undefined\n"),
  "nat in use": (ZN + "def f (s : ZN) (k : Nat) : ZN := if s.i < k then { s with i := k } else s\ndef m (x : List UInt8) : List UInt8 := let s : ZN := f ⟨2, rd x 0⟩ 5; put [] s.u\n", f"ZN | i:Nat u:{U} | (Nat × {U}) | undefined\n")})
NO = ["def m (p : P) : List UInt8 := put [] p.x", "def m (i : List UInt8) : P := ⟨rd i 0, 1⟩", "def m (i : List UInt8) (p : P) : List UInt8 := put [] p.x", "def m (p : P) (i : List UInt8) : List UInt8 := put [] p.x",
  "def m (p : P) : P := p", "def m (i : List UInt8) : R := ⟨⟨1, 2⟩, rd i 0, ⟨3, 4⟩⟩", "def m (w : W) : List UInt8 := put [] w.only", "def m (i : List UInt8) : W := ⟨rd i 0⟩", "def m : Nat → P → List UInt8\n  | 0, p => put [] p.x\n  | n + 1, p => m n p",
  "def m (i : List UInt8) : P × List UInt8 := (⟨1, 2⟩, [])", "def m (i : List UInt8) : List UInt8 := let p : P := ⟨1, 2⟩; p", "def m (i : List UInt8) : List UInt8 := let p : P := ⟨1, 2⟩; put [] p", "def m (i : List P) : List UInt8 := []", "def m (i : List UInt8) : List P := []"]
E = "inductive C where | r | g\n"
NO += [E + s for s in ["def m (c : C) : List UInt8 := match c with | .r => [] | .g => put [] 1", "def m (i : List UInt8) : C := .r", "def m (i : List UInt8) (c : C) : List UInt8 := []", "def m (i : List UInt8) : List UInt8 := C.r", "def m (i : List C) : List UInt8 := []",
  "def m (i : List UInt8) : List C := [.r]"]] + ["def m (p : Bool) : List UInt8 := if p then [] else put [] 1", "def m (i : List UInt8) : Bool := true", "def m (i : List UInt8) : Bool := rd i 0 == 1", "def m (i : List Bool) : List UInt8 := []", "def m (i : List UInt8) : List UInt8 := true"]
NO += [ZN + ZJ + s for s in ["def m (s : ZN) : List UInt8 := put [] s.u", "def m (i : List UInt8) : ZN := ⟨2, rd i 0⟩", "def m (i : List UInt8) (s : ZN) : List UInt8 := put [] s.u", "def m (i : List UInt8) : ZJ := ⟨2⟩", "def m (s : ZJ) : List UInt8 := []", "def m (n : Nat) : List UInt8 := []", "def m (i : List UInt8) : Nat := 3"]]
D = chk.S + "/typerec"; shutil.rmtree(D, ignore_errors=True); os.makedirs(D)
for n, (s, _) in REC.items(): open(f"{D}/{n.replace(' ', '_')}.src", "w").write(s)
B = "structure O where\n  buf : Buf\n  n : UInt64\nstructure X where\n  o : List UInt8\n  k : UInt64\nstructure Y where\n  only : Buf\n"; L = "structure L where\n  o : List UInt8\n"
NO += [B + s for s in ["def m (i : List UInt8) : X := ⟨put [] (rd i 0), 1⟩", "def m (x : X) : List UInt8 := x.o", "def m (i : List UInt8) : O := ⟨bnew, 1⟩", "def m (i : List UInt8) : Y := ⟨bnew⟩", "def m (y : Y) : List UInt8 := []"]]
NO += [L + s for s in ["def m (i : List UInt8) : L := ⟨put [] (rd i 0)⟩", "def m (i : L) : L := i", "def m (i : L) : List UInt8 := i.o", M]] + [L + "structure K where\n  l : L\ndef m (i : List UInt8) : K := ⟨⟨put [] 1⟩⟩"]
NO += [SH + s for s in ["def m (s : S) : List UInt8 := match s with | .circle r => put [] r | .rect w h => put [] w | .dot => []", "def m (i : List UInt8) : S := .dot", "def m (i : List UInt8) : List UInt8 := S.dot", "def m (i : List S) : List UInt8 := []"]]
NO += ["def m (o : Option UInt64) : List UInt8 := match o with | none => [] | some x => put [] x", "def m (i : List UInt8) : Option UInt64 := none", "def m (i : List UInt8) : Option UInt64 := some (rd i 0)", "def m (i : List UInt8) : Option (List UInt8) := some i",
  "def m (i : List UInt8) : List UInt8 := none", "def m (i : Option (List UInt8)) : List UInt8 := []", "def m (i : List (Option UInt64)) : List UInt8 := []"]
for k, s in enumerate(NO): open(f"{D}/no{k}.src", "w").write(P + R + W + s + "\n")
v = chk.run(D, [(n.replace(" ", "_"), s) for n, (s, _) in REC.items()] + [(f"no{k}", P + R + W + s + "\n") for k, s in enumerate(NO)])   # Lean is asked about every program: what nano accepts, Lean accepts
for n, (_, r) in REC.items(): n = n.replace(" ", "_"); assert v[n] == "ACCEPT", (n, v[n]); g = open(f"{D}/{n}.rec").read(); assert g == r, (n, g, r)
for k, s in enumerate(NO): assert v[f"no{k}"].startswith("REJECT"), (s, v[f"no{k}"])
print(len(REC), "records as expected;", len(NO), "programs with a structure, an enum, a Bool, a type with fields or an Option as input or output refused; BAD 0")
