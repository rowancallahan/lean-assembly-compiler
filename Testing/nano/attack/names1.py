"""names1.py : ideas about NAMES (scoping, clashes, what a declaration defines).  See attack.py."""
P = "structure P where\n  x : UInt64\n  y : UInt64\n"
C = "inductive C where\n  | red | green | blue\n"
M = "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
G = "def g (a b : UInt64) : UInt64 := "
def ideas():
    I = {}
    # a field's name is a local in the types of the later fields
    I["field hides a type"] = [
        ("struct", "structure A where\n  v : UInt64\nstructure B where\n  A : UInt64\n  q : A\n" + G + "let r : B := ⟨a, ⟨b⟩⟩; r.q.v\n" + M),
        ("same field", "structure A where\n  v : UInt64\nstructure B where\n  A : A\n" + G + "let r : B := ⟨⟨a⟩⟩; r.A.v + b\n" + M),
        ("same field twice", "structure A where\n  v : UInt64\nstructure B where\n  A : A\n  q : A\n" + G + "let r : B := ⟨⟨a⟩, ⟨b⟩⟩; r.A.v + r.q.v\n" + M),
        ("enum", C + "structure B where\n  C : UInt64\n  q : C\n" + G + "let r : B := ⟨a, .red⟩; r.C + b\n" + M),
        ("enum, field C : C", C + "structure B where\n  C : C\n  q : C\n" + G + "let r : B := ⟨.blue, .red⟩; match r.q with | .red => a | _ => b\n" + M),
        ("own name", "structure B where\n  B : UInt64\n  q : UInt64\n" + G + "let r : B := ⟨a, b⟩; r.B + r.q\n" + M),
        ("hidden, two later", "structure A where\n  v : UInt64\nstructure B where\n  z : UInt64\n  A : UInt64\n  k : UInt64\n  q : A\n" + G + "let r : B := ⟨a, a, a, ⟨b⟩⟩; r.q.v\n" + M),
        ("unused", "structure A where\n  v : UInt64\nstructure B where\n  A : UInt64\n  q : A\n" + G + "a + b\n" + M),
        ("Bool as a field", "structure B where\n  Bool : UInt64\n  q : Bool\n" + G + "let r : B := ⟨a, true⟩; r.Bool + b\n" + M),
        ("Bool as a field, only", "structure B where\n  Bool : UInt64\n  q : UInt64\n" + G + "let r : B := ⟨a, b⟩; r.Bool + b\n" + M),
        ("field after field", P + "structure B where\n  x : P\n  P : UInt64\n  y : P\n" + G + "a + b\n" + M),
    ]
    # the constructor's name in the enum's own declaration / after it
    I["constructor named like a type"] = [
        ("own", "inductive C where\n  | C | D\n" + G + "let c : C := .C; match c with | .C => a | .D => b\n" + M),
        ("own, C.C", "inductive C where\n  | C | D\n" + G + "let c := C.C; match c with | C.C => a | C.D => b\n" + M),
        ("own, deriving", "inductive C where\n  | C | D\n  deriving DecidableEq, Repr, BEq, Inhabited\n" + G + "let c : C := .C; if c == .D then a else b\n" + M),
        ("other", P + "inductive C where\n  | P | D\n" + G + "let c : C := .P; let p : P := ⟨a, b⟩; match c with | .P => p.x | .D => b\n" + M),
        ("like a def", "def f (a : UInt64) : UInt64 := a + 1\ninductive C where\n  | f | D\n" + G + "let c : C := .f; match c with | .f => f a | .D => b\n" + M),
        ("pattern without dot", C + "def h (c : C) : UInt64 := match c with | red => 1\n" + G + "h .blue + a + b\n" + M),
        ("two enums, same ctors", C + "inductive D where\n  | red | green\n" + G + "let c : C := .red; let d : D := .red; match c with | .red => (match d with | .red => a | .green => 1) | _ => b\n" + M),
    ]
    # what `deriving` declares, one class or two, repeated, one constructor or many
    cl = ["DecidableEq", "BEq", "Repr", "Inhabited"]
    L = [[c] for c in cl] + [[a, b] for a in cl for b in cl] + [["DecidableEq", "BEq", "DecidableEq"], ["BEq", "BEq", "BEq"], cl, cl[::-1], cl + cl]
    I["deriving lists"] = []
    for l in L:
        for nm, c in (("1", "| red"), ("2", "| red | green"), ("3", "| red | green | blue")):
            D = f"inductive C where\n  {c}\n  deriving {', '.join(l)}\n"
            I["deriving lists"].append((f"{l} {nm}", D + G + "let c : C := .red; match c with " + " ".join(f"{x} => a" for x in c.replace("| ", "| .").replace(" | .", "\n| .").split("\n")) + "\n" + M))
            if "BEq" in l or "DecidableEq" in l:
                I["deriving lists"].append((f"{l} {nm} ==", D + "def h (c d : C) : UInt64 := if c == d then 1 else 2\n" + G + "h .red .red + a + b\n" + M))
            if "DecidableEq" in l: I["deriving lists"].append((f"{l} {nm} =", D + "def h (c d : C) : UInt64 := if c = d then 1 else 2\n" + G + "h .red .red + a + b\n" + M))
    # constructors and fields named like something Lean makes, per number of constructors and per class
    bad = "mk rec recOn casesOn ctorIdx toCtorIdx noConfusion noConfusionType noConfusionEnum _sizeOf_1 _sizeOf_inst ctorElim ctorElimType ofNat ofNat_ctorIdx below brecOn elim match_1 injEq inj sizeOf_spec sizeOf beq decEq default repr reprPrec eq_def instBEq ext eta ind binductionOn ndrec ndrecOn hash _x x' _0 a1 toNat ofCtorIdx ctorIdx_ofNat ofNat_toCtorIdx enumToNat".split()
    I["constructor names"] = [(f"{b} {k} {d}", f"inductive C where\n  | {b}" + "".join(f" | z{i}" for i in range(k - 1)) + (f"\n  deriving {d}" if d else "") + "\n" + G + f"let c : C := .{b}; match c with | .{b} => a" + "".join(f" | .z{i} => b" for i in range(k - 1)) + "\n" + M)
        for b in bad for k in (1, 2, 4) for d in ("", "DecidableEq", "BEq, Repr, Inhabited")]
    I["field names"] = [(f"{b} {k}", f"structure Q where\n  {b} : UInt64\n" + "".join(f"  z{i} : UInt64\n" for i in range(k - 1)) + G + f"let q : Q := {{ {b} := a" + "".join(f", z{i} := b" for i in range(k - 1)) + f" }}; q.{b} + b\n" + M) for b in bad for k in (1, 2)]
    # a declaration named like something an EARLIER declaration made at the root, and the other way round
    I["instance names"] = []
    for c in cl:
        for o in ("def", "structure", "inductive", "param", "let", "field", "ctor", "loop"):
            n = f"inst{c}C"; D = f"inductive C where\n  | red | green\n  deriving {c}\n"
            t = {"def": f"def {n} (a : UInt64) : UInt64 := a\n" + G + f"{n} a + b\n", "structure": f"structure {n} where\n  x : UInt64\n" + G + "a + b\n", "inductive": f"inductive {n} where\n  | x | y\n" + G + "a + b\n",
                 "param": f"def h ({n} : UInt64) (c d : C) : UInt64 := " + ("if c == d then " + n + " else 3" if "Eq" in c else n) + "\n" + G + "h a .red .red + b\n", "let": G + f"let {n} := a; {n} + b\n", "field": f"structure Q where\n  {n} : UInt64\n" + G + f"let q : Q := ⟨a⟩; q.{n} + b\n",
                 "ctor": f"inductive E where\n  | {n} | y\n" + G + f"match E.{n} with | .{n} => a | .y => b\n", "loop": f"def {n} : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => {n} n (a + 1)\n" + G + f"{n} 3 a + b\n"}[o]
            I["instance names"] += [(f"{c} {o} after", D + t + M), (f"{c} {o} before", (t.split("def g")[0] + D + "def g" + t.split("def g")[1] if o in ("def", "structure", "inductive", "loop", "field", "ctor") else D + t) + M)]
    # names of the instance for a type whose instance already exists in Lean
    for t in ("OfDecidableEq", "OfNat", "UInt64", "Prop", "Dvd", "Name", "Type", "Empty2", "True", "LawfulCmpEq", "Nat'", "List'"):
        for c in cl: I.setdefault("instance exists in Lean", []).append((f"{t} {c}", f"inductive {t} where\n  | red | green\n  deriving {c}\n" + G + f"let c : {t} := .red; match c with | .red => a | .green => b\n" + M))
    # structures and enums named like nano's prelude, or like the words of nano's own output
    I["type named like the prelude"] = [(f"{n} {k}", (f"structure {n} where\n  x : UInt64\n" if k == "s" else f"inductive {n} where\n  | x | y\n" if k == "e" else f"def {n} (a : UInt64) : UInt64 := a\n") + G + "a + b\n" + M)
        for n in "rd len put Buf bnew bsize bget bset bpush bgetN bsetN len' m g Nat UInt64 UInt8 List ite cond Prod".split() for k in "sed"]
    # the entry `m` and the order
    I["declaration order"] = [
        ("struct after m", G + "a + b\n" + M + P), ("enum after m", G + "a + b\n" + M + C), ("enum after m, deriving", G + "a + b\n" + M + C + "  deriving BEq\n"),
        ("struct m", "structure m where\n  x : UInt64\n" + G + "a + b\n" + M), ("ctor m", "inductive C where | m | n\n" + G + "a + b\n" + M), ("struct used before", G + "let p : P := ⟨a, b⟩; p.x\n" + P + M),
        ("field type later", "structure Q where\n  p : P\n" + P + G + "a + b\n" + M), ("recursive", "structure P where\n  p : P\n" + G + "a + b\n" + M), ("same twice", P + P + G + "a + b\n" + M),
        ("struct = enum", P + "inductive P where | a | b\n" + G + "a + b\n" + M), ("def = struct", "def P (a : UInt64) : UInt64 := a\n" + P + G + "a + b\n" + M), ("struct = def", P + "def P (a : UInt64) : UInt64 := a\n" + G + "a + b\n" + M),
        ("def like a field", P + "def x (a : UInt64) : UInt64 := a + 9\n" + G + "let p : P := { x := x a, y := x b }; x p.x + p.y\n" + M), ("def like mk", P + "def mk (a : UInt64) : UInt64 := a + 9\n" + G + "let p := P.mk (mk a) b; mk p.x + p.y\n" + M)]
    return I
