"""layout1.py : ideas about LAYOUT, spacing and comments around the new constructs: every gap between two tokens is replaced by every kind of gap, one at a time, then PAIRS=n random pairs of them.
See attack.py.  A `~` is a gap without anything, a space a gap ` `; `^` a gap with a new line and two spaces."""
import os, random
M = "\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
GAPS = ["", " ", "\n", "\n ", "\n  ", "\n   ", "\n      ", " /- c -/ ", "/- c -/", " /-- d -/ ", "\n  /-- d -/\n  ", "\n/-- d -/\n", " /-! d -/ ", "\n/-! d -/\n", " -- c\n  ", " -- c\n", "  ", "\t", "\r\n  ", " ; ", " , "]
PD = "structure P where\n  x : UInt64\n  y : UInt64\n"; CD = "inductive C where\n  | red | green | blue\n  deriving DecidableEq\n"; H = "def f (c : C) (a : UInt64) : UInt64 := match c with | .red => a | _ => a + 1\n"
G = "def g (a b : UInt64) : UInt64 :="
T = {  # name: (before, the tokens, after)
 "structure": ("", "structure P where^x : UInt64^y : UInt64|def g (a b : UInt64) : UInt64 := a + b", ""),
 "structure, struct field": ("structure A where\n  v : UInt64\n", "structure P where^x : A^y : UInt64^z : A|def g (a b : UInt64) : UInt64 := a + b", ""),
 "enum": ("", "inductive C where^| red^| green | blue|def g (a b : UInt64) : UInt64 := a + b", ""),
 "enum, no where": ("", "inductive C | red | green|structure P where^x : C|def g (a b : UInt64) : UInt64 := a + b", ""),
 "enum, deriving": ("", "inductive C where^| red^| green^deriving BEq , Repr|def g (a b : UInt64) : UInt64 := a + b", ""),
 "record": (PD + G, "^let r : P := { x := a , y := b } ; r~.~x", ""), "record of calls": (PD + "def h (a : UInt64) : UInt64 := a\n" + G, "^let r : P := { x := h a , y := h b } ; h r~.~x", ""),
 "with": (PD + G, "^let r : P := ⟨a, b⟩; let s : P := { r with x := b , y := a } ; s~.~x + s.y", ""), "record, no ;": (PD + G, "^let r : P := { x := a , y := b }^r~.~x", ""),
 "anonymous": (PD + G, "^let r : P := ⟨ a , b ⟩ ; r~.~x", ""), "anonymous, no ;": (PD + G, "^let r : P := ⟨ a , b ⟩^r~.~x + r.y", ""), "mk": (PD + G, "^let r := P~.~mk a b ; r~.~x", ""), "mk, no ;": (PD + G, "^let r := P~.~mk a b^r~.~x", ""),
 "argument": (PD + "def h (p : P) (a : UInt64) : UInt64 := p.x + a\n" + G, "^h ⟨ a , b ⟩ b + h { x := a , y := b } a", ""),
 "number": (PD + G, "^let r : P := ⟨a, b⟩ ; r~.~1 - r~.~2", ""), "field of a call": (PD + "def h (a b : UInt64) : P := ⟨a, b⟩\n" + G, "^( h a b )~.~x - (P.mk a b)~.~y", ""), "field of a call, argument": (PD + "def h (a b : UInt64) : P := ⟨a, b⟩\ndef k (a b : UInt64) : UInt64 := a - b\n" + G, "^k ( h a b )~.~y a", ""),
 "destructuring": (PD + G, "^let r : P := ⟨a, b⟩ ; match r with^| ⟨ c , d ⟩ => c - d", ""), "destructuring a call": (PD + "def h (a b : UInt64) : P := ⟨a, b⟩\n" + G, "^match h a b with | ⟨ c , _ ⟩ => c + b", ""), "destructuring equations": (PD, "def k : P → UInt64 → UInt64^| ⟨ c , d ⟩ , e => c - d + e|def g (a b : UInt64) : UInt64 := k ⟨a, b⟩ 3", ""),
 "counter last": (PD, "def k : P → UInt64 → Nat → UInt64^| p , s , 0 => s^| p , s , n + 1 => k p ( s + p~.~x ) n|def g (a b : UInt64) : UInt64 := k ⟨a, b⟩ 3 4", ""), "structure, two in one type": ("", "structure P where^x : UInt64^y : UInt64|structure Q where^p : P^q : P|def g (a b : UInt64) : UInt64 := a + b", ""),
 "nested": (PD + "structure Q where\n  p : P\n  z : UInt64\n" + G, "^let q : Q := ⟨ ⟨ a , b ⟩ , 5 ⟩ ; let s : Q := { q with p := { x := b , y := a } } ; s~.~p~.~x - s~.~z", ""),
 "ctor argument": (CD + H + G, "^f .~red a + f C~.~green b", ""), "ctor let": (CD + H + G, "^let c : C := .~red ; f c a", ""), "ctor let, no ;": (CD + H + G, "^let c : C := C~.~red^f c a", ""),
 "match": (CD + G, "^let c : C := .green ; match c with^| .~red | .~blue => a^| C~.~green => b", ""), "match, catch-all": (CD + G, "^let c : C := .green ; match c with | .~red => a | _ => b", ""),
 "match in arm": (CD + G, "^let c : C := .green ; match c with^| .red => a^| _ => match c with^| .green => b^| _ => 7", ""),
 "==": (CD + G, "^let c : C := .green ; if c == .~red then a else b", ""), "≠": (CD + G, "^let c : C := .green ; if c ≠ C~.~red && a < b then a else b", ""),
 "Bool": ("def h (p q : Bool) : Bool := p && q\n" + G, "^let p : Bool := a < b && ! ( a == 3 ) ; if h p true || p then a else b", ""), "Bool, no ;": ("def h (p : Bool) (a : UInt64) : Bool := p && a < 3\n" + G, "^let p := h true a^if ! p then a else b", ""),
 "match Bool": ("def h (a : UInt64) : Bool := a < 3\n" + G, "^match h a with^| true => a^| false => b", ""),
}
def split(t, first):
    """tokens and gaps; `|def` and `|structure` start a declaration on a new line"""
    t = t.replace("|def ", "\n\0def ").replace("|structure ", "\n\0structure "); o, g, w = [], [], ""; i = 0
    if t[0] == "^": g0, i = "\n  ", 1
    else: g0 = ""
    g.append(g0)
    while i < len(t):
        c = t[i]
        if c in "~ ^\n": o.append(w); w = ""; g.append({"~": "", " ": " ", "^": "\n  ", "\n": "\n"}[c]); i += 2 if t[i + 1] == "\0" else 1
        else: w += c; i += 1
    o.append(w); return o, g
def join(o, g): return "".join(a + b for a, b in zip(g, o))
def ideas():
    r = random.Random(int(os.environ.get("SEED", 1))); n = int(os.environ.get("PAIRS", 60)); I = {}
    for k, (b, t, _) in T.items():
        o, g = split(t, b); S = {join(o, g): "as written"}
        for i in range(len(g)):
            for x in GAPS: S.setdefault(join(o, g[:i] + [x] + g[i + 1:]), f"gap {i} {x!r}")
        for _ in range(n):
            i, j = r.sample(range(len(g)), 2); h = g[:]; h[i] = r.choice(GAPS); h[j] = r.choice(GAPS); S.setdefault(join(o, h), f"gaps {i} {h[i]!r}, {j} {h[j]!r}")
        I["layout: " + k] = [(v + f" #{q}", b + s + M) for q, (s, v) in enumerate(S.items())]
    return I
