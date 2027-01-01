#!/usr/bin/env python3
"""lexgen.py [gate | full | PART [EVERY [FROM]]] : programs that differ from a right one in ONE token, generated from Lean's token table and nano's own words; Lean judges what nano accepts.  After `sh prep.sh`.  UNPROVEN test glue.
nano's lexer is written by hand: a token of Lean that it does not know is read as two of its own, and a stage may drop a word that no test ever put there.  First findings (2026-12-29, compiler of 693,656 bytes):
`value_of%b` (Lean has 34 tokens NAME% ; a wrong VALUE), `:=~~~a`, `a<-b`, `= a => e` for `fun a => e`, names in front of the first def.
words    every word token of Lean is in nano's table of refused words (kwres_gen.py) or a word of nano.  Lists, no programs
known    the first findings, and the same in other places
wordsym  tokens that are a word and a symbol (`clear%`, `sepBy(`, `s!`): the word as a name, the symbol right after it
symbols  every symbol token of Lean, Unicode included, put in front of, behind, or for each token of the programs `small`
root     every name that a file without imports has already (Lean's own list, roots.lean), declared again: def, loop, structure, inductive, enum, private def, in a namespace, as a second def
notword  names that differ from a refused word of Lean in one letter (one in each group of 8), or are longer or shorter by one: nano must accept each that Lean accepts
own      each of nano's own words and symbols for, or in front of, each token; each token left out; neighbours exchanged
near     each word and symbol of nano with one letter or byte changed (`structurf`, `Δ` for `λ`)
trivia   white space, comments, doc comments, attributes, private, section and namespace: one in every gap of 4 programs, two in a row between declarations; names of sections and namespaces
spaces   one or two spaces taken out of the programs `wide`, every kind of neighbours
numbers  every string of up to 3 characters (4: a smaller set) of `0123789xXbBoOeE._afF-'` as a number
ops      every two binary operators in a row, three of a smaller set, with ¬ ! ~~~ and brackets, as a value, a condition, an operand
deep     1 to 130 brackets, ifs, matches, lets inside each other, also with one end missing or too many
arms     match: every pattern of a list in each arm, with `|` between two, for one value, a pair, two values and a loop
types    every type at every place of a type, with every kind of value
auto     names that Lean makes itself for a type (`rec`, `casesOn`), as field, constructor, def; numbers after a dot
big      the constructs of limits.py around the size where the compiler refuses or stops
newbytes (this and built are not in gate and full until this branch has the compiler with `Bytes`) `Bytes` as a type in every place, as a name, mixed with `List UInt8`
built    `rd`, `len`, `len'` on lists that the program built and on the input, with both words for the type
cut      the program ends after each token; or the definition does, and the driver follows
splice   a run of 1 to 12 tokens left out, doubled, or replaced by a run out of another program (EVERY: how many, FROM: seed)
clash    one name for two or three things (def, loop, structure, enum, sum, constructor, field, section, namespace, parameter, let, pair, arm, Nat) and every way to use it
chars    a character put in, left out, exchanged at a random place of the programs `wide` (EVERY: how many, FROM: seed)
lexbase.json: `small`, 32 programs; `wide`, 148 accepted programs that hold 888 of the 1,182 kinds of neighbouring tokens of 5,584 accepted test programs."""
import itertools, json, os, random, re, subprocess, sys
from judge import H, TOK, judge, comp
sys.path.insert(0, H + "/../../scripts"); from kwres_gen import WORDS
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*$"); BASE = json.load(open(H + "/lexbase.json")); G = "def g (a b : UInt64) : UInt64 := "; M = "def m (i : List UInt8) : List UInt8 := put [] (g (rd i 0) (rd i 1))\n"
LEAN = [x for x in subprocess.run(["lean", H + "/tokens.lean"], capture_output=True, text=True, check=True).stdout.split("\n") if x]; assert len(LEAN) > 480 and "fun" in LEAN and ":=~" in LEAN
NANO = "def let have if then else fun match with structure where inductive deriving namespace section end open private _".split()   # words of nano's own that are tokens of Lean
OWN = "def let have UInt64 if then else Nat Buf List UInt8 Bool Option len' rd len put bnew bsize bget bset bpush fun λ ↦ match with structure where inductive true false deriving DecidableEq BEq Repr Inhabited none some namespace section end open private a b g 0 3 _ x P C red ( ) : + - * ; , | < [ ] / % > ! . = { } ⟨ ⟩ → := => == × <| |> >= <= != && || &&& ||| <<< >>> ^^^ ~~~ ≤ ≥ ≠ ∧ ∨ ¬ =~ $".split() + [" .", " .red", "@[inline]", ".x"]
RICH = [   # what `small` lacks: a list of patterns with `|`, pipes in every place, a constructor as an argument, layout without `;`, comments in front of a def.  own, cut and spaces change these as well
 "inductive C where\n  | red | green | blue\ndef k (x : UInt64) (y : C) : UInt64 := match y with | .red | .green => x | .blue => x + 2\n" + G + "k 5 .red + k a C.blue\n" + M,
 "inductive C where\n  | red | green | blue\nderiving DecidableEq\ndef n (c : C) : C := match c with | C.red | .blue => .green | _ => .red\n" + G + "if n (if a < b then .red else .green) == .green then a else b\n" + M,
 "def f (x : UInt64) : UInt64 := x * 3 + 1\n" + G + "let c := a |> f\n  let d := f <| c + b\n  (if a == b then c else d |> f) + d\n" + M,
 "def f (x : UInt64) : UInt64 := x * 3 + 1\n" + G + "let c := (a |> f) == b; if (c || a < (b |> f)) then f <| f <| a else match b with | 3 => a |> f | _ => a + b |> f |> f\n" + M,
 "def q (a b : UInt64) : Bool := (a < b || a == 3) && !(b == 7)\n" + G + "if q a b ∧ ¬ a = 5 then a else if a ≠ b then 1 else 2\n" + M,
 G + "match a with\n  | 1 | 2 | 3 => b\n  | 0 =>\n    let c := b + 1\n    c * 2\n  | c => c - b\n" + M,
 G + "let c :=\n    (if b == 3 then a\n    else b)\n  let d :=\n    c + 1\n  d - a\n" + M,
 "def k : UInt64 → UInt64 → UInt64 := fun x y => x - y\ndef h : UInt64 → UInt64\n  | 3 => 1\n  | x => x + 1\ndef l : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => l n (x * 3)\n" + G + "k (h a) b + l 2 a\n" + M,
 "/-- a -/\n@[inline] def f (x : UInt64) : UInt64 := x\n/-- -- b -/\n -/ def h (x : UInt64) : UInt64 :=\n  f x\n" + G + "h a + b\n" + M,
 "structure S where\n  x : UInt64\n  o : Option UInt64\n  y : UInt64\n" + G + "let p : S := ⟨a, some b, 3⟩; let q : S := { p with x := p.x + 1 }; match p.o with | some y => y - q.x | none => q.y\n" + M,
 "inductive K where\n  | no | one (x : UInt64) | two (x y : UInt64)\ndef k (c : K) : UInt64 := match c with | .no => 0 | .one x => x | .two x _ => x + 1\n" + G + "k (.one a) + k (K.two a b) + k .no\n" + M,
 "section\nprivate def h (p : UInt64) : UInt64 := p * 3\nend\n" + G + "let (x, y) := (h a, b); x - y\n" + M]
CMP = ("def let have if then else fun match with structure where inductive deriving namespace section end open private true false some none Option UInt64 Nat Buf Bool List UInt8 DecidableEq BEq Repr Inhabited len' rd len put bnew bsize bget bset bpush inline noinline specialize always_inline reducible macro_inline inst instAdd instS rec recOn casesOn noConfusion below brecOn ndrec "
       "x y fst snd mk toNat toUInt64 toUInt8 ofNat size push get set beq decide not and or max min Int Float Int8 Float32 UInt16 id List.nil Unit Char String Type Prop Sort Main main at do for in by have show from instance class theorem mutual").replace("List.nil ", "").split()   # words that nano's source compares, or that sit next to them
LET = "abcdefghijklmnopqrstuvwxyz"; PLACE = [   # {w}: a name in every place where one may stand; each program is right if {w} may be a name at all
 G + "let {w} := a + 1; {w} * 3 + b\n", G + "let {w} := a\n  let c := {w} + 1\n  c - b\n", G + "match b with\n  | 3 => a\n  | {w} => {w} + 1\n", G + "match b with\n  | 3 => let {w} := a\n    {w}\n  | _ => b + 1\n", G + "let {w} := a; match {w} with\n  | 3 => {w}\n  | _ => b\n",
 "def g ({w} c : UInt64) : UInt64 := {w} - c\n", "def {w} (x : UInt64) : UInt64 := x * 3\n" + G + "let c := {w} a\n  c + b\n", "def {w} (x : UInt64) : UInt64 := x * 3\n" + G + "(a |> {w}) + b\n", "private def {w} (x : UInt64) : UInt64 := x * 3\n" + G + "{w} a % {w} b\n", "def {w} : UInt64 → UInt64 := fun {w} => {w} + 1\n" + G + "{w} a + b\n", "def {w} : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => {w} n (x + 1)\n" + G + "{w} 3 a + b\n", "def l : Nat → UInt64 → UInt64\n  | 0, x => x\n  | {w} + 1, x => l {w} (x + 1)\n" + G + "l 3 a + b\n",
 "structure {w} where\n  x : UInt64\n  y : UInt64\n" + G + "let p : {w} := ⟨a, b⟩; p.x - p.y\n", "structure Q where\n  {w} : UInt64\n  z : UInt64\n" + G + "let p : Q := { {w} := a, z := b }; p.{w} - p.z\n", "structure Q where\n  z : UInt64\n  {w} : UInt64\n" + G + "let p : Q := ⟨a, b⟩; let q : Q := { p with {w} := 3 }; q.z - q.{w}\n",
 "inductive {w} where\n  | red | blue\nderiving DecidableEq\n" + G + "let c : {w} := if a < b then .red else {w}.blue; if c == {w}.red then a else b\n", "inductive K where\n  | {w} | blue\nderiving DecidableEq\n" + G + "let c := K.{w}; if c == .{w} then a else b\n", "inductive K where\n  | red | {w} (x : UInt64)\n" + G + "let c := K.{w} a; match c with | .{w} x => x | .red => b\n", "inductive K where\n  | red | one ({w} : UInt64)\n" + G + "let c := K.one a; match c with | .one {w} => {w} | .red => b\n",
 "namespace {W}\ndef f (x : UInt64) : UInt64 := x + 1\n" + G + "f a + b\n" + M + "end {W}\n", "namespace A1\ndef {w} (x : UInt64) : UInt64 := x + 1\n" + G + "{w} a + b\n" + M + "end A1\n",
 G + "let ({w}, c) := (a, b); {w} - c\n", "def h (o : Option UInt64) : UInt64 := match o with | some {w} => {w} | none => 7\n" + G + "h (some a) + b\n", G + "let {w} : UInt64 := a; if {w} < b then {w} else b\n", "@[inline] def {w} (x y : UInt64) : Bool := x == y\n" + G + "if {w} a b then 1 else 2\n"]
def changed(w, r):
    """w with one letter changed, one left out, one put in, at every place; the letter in turn a small one, one next to it, the other case, a digit"""
    V = set()
    for i in range(len(w) + 1):
        for c in (r.choice(LET), r.choice(LET.upper() + "0123456789_'")): V |= {w[:i] + c + w[i + 1:], w[:i] + c + w[i:]}
        V |= {w[:i] + w[i + 1:], w[:i] + w[i:i + 1].swapcase() + w[i + 1:]}
        if i < len(w) and w[i].isalpha(): V |= {w[:i] + chr(ord(w[i]) + 1) + w[i + 1:], w[:i] + chr(ord(w[i]) - 1) + w[i + 1:]}
    return sorted(v for v in V if IDENT.match(v) and v != w and v != "_")
def names():
    """a word that nano compares, one letter changed, out or in, at every place of the word and in every place where a name stands (first the names, then the places, so that a stride meets every name); the reserved roots and nano's own words in every place"""
    def at(k, v): p = PLACE[k % len(PLACE)].replace("{w}", v).replace("{W}", v[:1].upper() + v[1:] + ("" if v[-1:].isdigit() else "7")); return p if "\ndef m" in p else p + M
    r = random.Random(5); V = {}; W = list(CMP)
    for w in W: [V.setdefault(v, w) for v in changed(w, r)]
    P = {}; V = list(V.items())
    for k in range(len(PLACE)):
        for j, (v, w) in enumerate(V): P.setdefault(at(j + k, v), f"{w}, {v}")
        for j, w in enumerate(W): P.setdefault(at(j + k, w), f"{w} itself")
    return P
def stray():
    """one or two words where no word may stand: behind an enum, a structure, `section`, `end`, `deriving`, in front of the first command, with and without a namespace around it (found the wrong accept `| red | blue Bool`)"""
    M1 = "def m (i : List UInt8) : List UInt8 := put [] (g (rd i 0) (rd i 1))\n"; G1 = "def g (a b : UInt64) : UInt64 := a\n"; H1 = "def h (p : UInt64) : UInt64 := p\n"; P = {}
    W = sorted(set(CMP) | set("true false Bool private noncomputable partial deriving BEq DecidableEq Repr Inhabited Bool.true Bool.false (Bool) .red Bool.x C red 3 () : ; , [] | not and or decide".split()))
    F={"enum last":"inductive C where\n  | red | blue {w}\n"+G1,"enum last nl":"inductive C where\n  | red | blue\n{w}\n"+G1,"enum mid":"inductive C where\n  | red {w} | blue\n"+G1,"enum where":"inductive C where {w}\n  | red | blue\n"+G1,"enum name":"inductive C {w} where\n  | red | blue\n"+G1,"enum end":G1+"inductive C where\n  | red | blue {w}\n",
"deriv":"inductive C where\n  | red | blue\nderiving {w}\n"+G1,"deriv2":"inductive C where\n  | red | blue\nderiving DecidableEq {w}\n"+G1,"deriv3":"inductive C where\n  | red | blue\nderiving DecidableEq, {w}\n"+G1,"field ctor":"inductive C where\n  | red (x : UInt64) {w} | blue\n"+G1,"field last":"inductive C where\n  | red | blue (x : UInt64) {w}\n"+G1,"field in":"inductive C where\n  | red | blue (x {w} : UInt64)\n"+G1,
"struct last":"structure S where\n  x : UInt64\n  y : UInt64 {w}\n"+G1,"struct name":"structure S {w} where\n  x : UInt64\n"+G1,"struct where":"structure S where {w}\n  x : UInt64\n"+G1,"struct nl":"structure S where\n  x : UInt64\n{w}\n"+G1,"struct mk":"structure S where\n  mk :: {w}\n  x : UInt64\n"+G1,
"front":"{w} "+H1+G1,"section":"section\n{w} "+H1+"end\n"+G1,"section name":"section {w}\n"+H1+"end {w}\n"+G1,"section name1":"section {w}\n"+H1+"end\n"+G1,"end name":"section\n"+H1+"end {w}\n"+G1,"two sections":"section\nsection\n{w} "+H1+"end\nend\n"+G1,"sect2":H1+"section\n{w}\n"+G1+"end\n","sect end":"section\n"+H1+"{w}\nend\n"+G1,"empty":"section\n{w}\nend\n"+H1+G1,"after end":"section\n"+H1+"end\n{w}\n"+G1,
"behind":H1+"{w}\n"+G1,"behind enum":"inductive C where\n  | red | blue\n"+H1+"{w}\n"+G1,"private":"{w} private "+H1+G1,"private2":"private {w} "+H1+G1,"sect enum":"section\n{w} inductive C where\n  | red | blue\nend\n"+G1,"sect struct":"section\n{w} structure C where\n  a : UInt64\nend\n"+G1,"def name":"def {w} h (p : UInt64) : UInt64 := p\n"+G1,"def name2":"def h {w} (p : UInt64) : UInt64 := p\n"+G1,"def arg":"def h (p : UInt64) {w} : UInt64 := p\n"+G1,"def ty":"def h (p : UInt64) : UInt64 {w} := p\n"+G1,"def ty0":"def h (p : UInt64) : {w} UInt64 := p\n"+G1,"open":"open {w}\n"+G1,"open in":"inductive C where\n  | red\nopen C {w}\n"+G1,"open in0":"inductive C where\n  | red\nopen {w} C\n"+G1}
    for k, f in F.items():
        for w in W: [P.setdefault(f.replace("{w}", x) + M1, (k, x)) for x in (w, *[y for z in ("Bool", "true", "false") for y in (f"{w} {z}", f"{z} {w}")])]
    for t, k in list(P.items()): P.setdefault(t.replace("def m (", "def uu (x : UInt64) : UInt64 := if true then x else 1\ndef m ("), ("true", *k))
    for t, k in list(P.items()):
        P.setdefault("namespace Nn7\n" + t + "end Nn7\n", ("ns", *k))
        if t.startswith(("inductive", "structure")): P.setdefault("def h0 (p : UInt64) : UInt64 := p\n" + t, ("second", *k))
    return P
def every():
    """words that a stage treats specially, and a plain name, alone and in pairs, in front of every token of the rich programs, each also behind `section` and in a namespace, with a `true` in the text"""
    W = "Bool true false True False some none Option instance deriving where namespace section end open foo foo.bar .red Unit Prod Nat private theorem example variable abbrev mutual".split(); P = {}; U = "def uu (x : UInt64) : UInt64 := if true then x else 1\n"
    V = W + [f"{x} {y}" for x in ("Bool", "foo", "true", "Option") for y in ("Bool", "foo", "true", "Option")] + ["Bool foo bar", "foo : Bool", "(foo : Bool)", "| foo", "| Bool"]
    for b in RICH:
        for t, k in ((b, ""), *([] if "namespace" in b or "section" in b else [("section\n" + U + b.rstrip("\n") + "\nend\n", "section"), ("namespace Nn7\n" + U + b.rstrip("\n") + "\nend Nn7\n", "namespace")])):
            for x in body(t): a = x.span()[0]; [P.setdefault(t[:a] + w + " " + t[a:], (k, x[0], w)) for w in V]
    return P
def pipes():
    """comparisons, words and brackets on both sides of `|>` and `<|`, in every place of a value; an operand missing"""
    P = {}; F = "def f (x : UInt64) : UInt64 := x * 3 + 1\ndef h (x : UInt64) : Bool := x < 9\ndef e (x y : UInt64) : UInt64 := x - y\n"; O = "+ - % &&& <<< < ≤ == != = ≠ && || ∧ ∨ |> <| , : ; := => | then else".split()
    E = [x for o in O for x in (f"a {o} b |> f", f"a |> f {o} b", f"f <| a {o} b", f"a {o} f <| b", f"(a {o} b) |> f", f"a {o} (b |> f)", f"(f <| a) {o} b", f"a {o} b |> h", f"h <| a {o} b", f"a {o} b |> e 3", f"e 3 <| a {o} b", f"a {o} |> f", f"a |> {o} f", f"f <| {o} b", f"a |> f {o}")]
    E += ["a |>", "|> f", "f <|", "<| a", "a |> (f)", "a |> f b", "a |> e b", "¬ a |> h", "!a |> h", "!(a |> h)", "~~~a |> f", "a |> f.x", "a |> (fun x => x)", "if a |> h then 1 else 2", "if a == b then a else b |> f", "(if a == b then a else b) |> f", "match a with | 3 => b | _ => b |> f", "(match a with | 3 => b | _ => b) |> f", "f <| if a < b then a else b", "f <| match a with | 3 => b | _ => a", "f <| let c := a; c", "let c := a; c |> f", "(a : UInt64) |> f", "(a, b) |> f", "[a] |> f", "a |> f |> h", "h <| f <| a", "f <| a |> f", "a |> f <| b"]
    for x in dict.fromkeys(E):
        for c in ("{}", "({})", "let c := {}; c", "let c := {}\n  c", "if {} then 1 else 2", "if ({}) then 1 else 2", "let c := {}; if c then 1 else 2", "match a with | 3 => {} | _ => b", "match a with | 3 => b | _ => {}", "match {} with | 3 => 1 | _ => 2", "f ({})", "e a ({})", "({}) + b", "if a < b then {} else a", "if a < b then a else {}", "(let c := {}; c, a).1"): P[F + G + c.replace("{}", x) + "\n" + M] = (c, x)
        P[F + f"def q (a b : UInt64) : Bool := {x}\n" + G + "if q a b then 1 else 2\n" + M] = ("Bool", x)
    return P
def toks(b): return list(TOK.finditer(b))
def body(b): return [x for x in toks(b) if x.start() < (b.rfind("def m") if b.rfind("def m") > 0 else len(b))]   # not the driver
def words():
    # the tokens that only `import Lean` brings are no tokens in a file without imports: such a word is a name there
    I = set(open(H + "/tokens_init.txt").read().split("\n")) - {""}; miss = [w for w in I if IDENT.match(w) and w not in WORDS and w not in NANO]; print(f"words: {sum(bool(IDENT.match(w)) for w in I)} word tokens, not refused by nano: {miss}"); return len(miss)
def wordsym():
    P = {}
    for t in LEAN:
        r = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_']*)([^A-Za-z0-9_'].*)", t)
        if not r: continue
        w, s = r.groups(); o = {"%": ["{w}%3", "b + {w}%b", "{w}%(b)", "{w} % b"], "!": ["if {w}!=b then 1 else 2"], "λ": ["{w}"], "?": ["{w}"], "(": []}.get(s[0], ["{w}" + s + "a"])
        for e in o: P[G + f"let {w} := a; let b := a + 7; " + e.replace("{w}", w) + "\n" + M] = t
        for e in ("{w}" + s[0] + "a)", "{w} (a)", "{w}(a)%3", "{w}%a"): P[f"def {w} (x : UInt64) : UInt64 := x + 1\n" + G + e.replace("{w}", w) + "\n" + M] = t
        P[G + f"match a with | 3 => 1 | {w} => {w}%b\n" + M] = t; P[f"structure Q where\n  {w} : UInt64\n  y : UInt64\n" + G + f"let p : Q := ⟨a, b⟩; p.{w}%b\n" + M] = t
    return P
def symbols():
    P = {}
    for b in BASE["small"]:
        m = body(b)
        for T in LEAN:
            if IDENT.match(T): continue
            for i, x in enumerate(m):
                a, z = x.span()
                for s in ("", " "): P.setdefault(b[:a] + T + s + b[a:], T); P.setdefault(b[:z] + s + T + b[z:], T)
                P.setdefault(b[:a] + T + b[z:], T); P.setdefault(b[:a].rstrip(" ") + T + b[z:].lstrip(" "), T)
                if i + 1 < len(m): P.setdefault(b[:a] + T + b[m[i + 1].end():], T)
    return P
def root():
    L = subprocess.run(["lean", H + "/roots.lean"], capture_output=True, text=True, check=True).stdout.split("\n"); W = [x.split(" ", 1)[1] for x in L if x]; W = [w for w in dict.fromkeys(W) if IDENT.match(w)]; assert len(W) > 1500 and "Add" in W; E = "\n" + G + "a + b\n" + M
    F = ("def {w} (x : UInt64) : UInt64 := x + 1", "structure {w} where\n  x : UInt64\n  y : UInt64", "inductive {w} where\n  | red | blue\nderiving DecidableEq", "def {w} : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => {w} n (a + 1)", "inductive {w} where\n  | red (x : UInt64) | blue", "private def {w} (x : UInt64) : UInt64 := x + 1", "namespace N\ndef {w} (x : UInt64) : UInt64 := x + 1\nend N", "def h (x : UInt64) : UInt64 := x\ndef {w} : UInt64 := 3")
    return {f.replace("{w}", w) + E: w for f in F for w in W}   # every one: each leaf of nano's name table has its own words
def notword():
    P = {}
    for w in sorted(set(WORDS) | {x for x in LEAN if IDENT.match(x)}):
        for i in sorted({min(k + 3, len(w) - 1) for k in range(0, len(w), 8)} | {len(w) - 1}):
            for c in "qZ7": P[w[:i] + c + w[i + 1:]] = w
        P[w + "q"] = P[w[:-1]] = P[w[:-1] + "_"] = P[w + "'"] = w
    return {G + f"let {v} := a + 1; {v} * 3 + b\n" + M: f"{w}, {v}" for v, w in P.items() if IDENT.match(v) and v not in WORDS and v not in NANO and v not in LEAN and v != "_" and v not in ("a", "b")}
def own():
    P = {}
    for b in RICH + BASE["small"] + BASE["wide"]:
        m = body(b)
        for i, x in enumerate(m):
            a, z = x.span(); P.setdefault(b[:a] + b[z:], (x[0], "left out"))
            for w in OWN: P.setdefault(b[:a] + w + b[z:], (x[0], w)); P.setdefault(b[:a] + w + " " + b[a:], ("in front of", x[0], w))
            if i + 1 < len(m): y = m[i + 1]; P.setdefault(b[:a] + y[0] + " " + x[0] + b[y.end():], (x[0], y[0], "exchanged"))
    return P
def near():
    P = {}; S = sorted(BASE["small"] + BASE["wide"], key=len); A = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'"
    for w in sorted({x[0] for b in S for x in toks(b) if x[0] in OWN and len(x[0]) > 1 and x[0].isascii() and x[0][0].isalpha()}):
        V = {w[:i] + c + w[i + 1:] for i in range(len(w)) for c in (A[(A.index(w[i]) + 1) % 26 if w[i].islower() else (A.index(w[i]) + 1) % 64], w[i].swapcase(), "x")} | {w[:-1], w + "s", w + "'", w + "1", "x" + w, w[1:], w + w[-1], w[:-1] + w[-1] * 2} | {w[:8] + "x" * (len(w) - 8), w[:8]}
        B = [b for b in S if any(x[0] == w for x in toks(b))][:4]
        for v in V - {w, ""}:
            for b in B:
                P[re.sub(rf"(?<![\w'.]){re.escape(w)}(?![\w'])", v, b)] = f"{w}, {v}"; x = next(x for x in toks(b) if x[0] == w); P[b[:x.start()] + v + b[x.end():]] = f"{w}, {v}, once"
    for c in sorted({c for b in S for c in b if ord(c) > 127}):
        e = c.encode(); V = set()
        for i in range(len(e)):
            for k in range(256):
                try: V.add((e[:i] + bytes([k]) + e[i + 1:]).decode())
                except UnicodeDecodeError: pass
        for v in V - {c}:
            for b in [b for b in S if c in b][:2]: P[b.replace(c, v)] = f"{c}, {v!r}"
    for t in ("&&&", "|||", "<<<", ">>>", "^^^", "~~~", ":=", "=>", "==", "!=", "&&", "||", "<|", "|>", "<=", ">=", "@[inline]", "=~"):
        B = [b for b in S if any(x[0] == t for x in toks(b)) or t in b][:4]
        for i in range(len(t)):
            for c in "!$%&'*+-./:<=>?@^|~aA0_ ()[]{},;\\#`\"":
                for v in (t[:i] + c + t[i + 1:], t[:i] + t[i + 1:], t[:i] + c + t[i:]):
                    for b in B: P[b.replace(t, v, 1)] = f"{t}, {v}"
    return P
TRIV = [" ", "\n", "\t", "\r", "\r\n", "\r\n\r\n", " \r", "\f", "\v", "\0", "\u00a0", "\u200b", "\ufeff", "-- c\n", "--\n", "-- c", "--", "-- c\r\n", "-- c\r", "-- \t c\n", "-- /- \n", "-- -/\n", "/- c -/", "/-c-/", "/--/", "/-/", "/- -/", "/---/", "/- /- n -/ -/", "/- /- n -/", "/- n -/ -/", "/-/-n-/-/", "/- /- /- -/ -/ -/", "/- - / -/", "/- -/-/",
 "/- -- -/", "/- -- -/\n", "/-\n-/", "/-\t-/", "/-\r-/", "/-\r\n-/", "/- λ × -/", "/- \" -/", "/-", "/- a", "-/", "- /", "/", "-", "/-- d -/", "/--d-/", "/-- d\n e -/", "/-- d", "/-- /- n -/ -/", "/-- /- n -/", "/-- -- -/", "/-- d -/ /-- e -/", "/-- d -/ /-! e -/", "/-! d -/ /-- e -/", "/-! d -/", "/-!-/", "/-!d-/", "/-! /- n -/ -/", "/-! d",
 "@[inline]", "@[ inline ]", "@[inline,noinline]", "@[inline, inline]", "@[inline,]", "@[]", "@[ ]", "@[,inline]", "@[inline noinline]", "@[noinline]", "@[specialize]", "@[always_inline]", "@[inlin]", "@[inlinE]", "@[specializE]", "@[specialixe]", "@[noinlinX]", "@[macro_inline]", "@[reducible]", "@[simp]", "@[inline", "@[inline\n]", "@[inline\t]", "@[\ninline]", "@[inline -- c\n]", "@[inline /- c -/]", "@[/- c -/ inline]", "@ [inline]", "@[inline] @[inline]", "@[inline] /-- d -/", "/-- d -/ @[inline]", "/-- d -/ @[inline] private", "@[inline] private", "private @[inline]", "private", "private private", "private /-- d -/", "/-- d -/ private", "/-- d -/ -- c\n", "/-- d -/ /- c -/", "@[inline] -- c\n", "@[inline] /- c -/",
 "section", "section\nend", "end", "end\nsection", "section S\nend S", "section S\nend", "section\nend S", "section S\nend T", "section\nsection\nend\nend", "section A\nsection B\nend B\nend A", "section A\nsection B\nend A\nend B", "namespace N\nend N", "namespace N\nend", "namespace\nend", "namespace N\nend M", "namespace N\nnamespace M\nend M\nend N", "namespace N\nsection\nend\nend N", "namespace N\nsection\nend N\nend", "/-- d -/ section\nend", "/-- d -/ namespace N\nend N", "/-! d -/ section\nend", "@[inline] section\nend", "private section\nend"]
NAMES = "S s S1 S_ _S S' s1 Int Int8 Int32 Int8x Intx8 In8 int8 Inu8 Jnt8 Imt8 Float Float32 Float64 Float3x Floaf32 Floot32 Flaat32 Fmoat32 Gloat32 float32 FLOAT32 Nat Nat8 Bool Bool1 UInt8 UInt64 UInt16 UInt3 List Fin Fin8 Char String Type Prop Sort Main main rec inst instS instAdd A.B S.1 S.s 3 3S 0 end def section namespace private open in where structure x n i0 Buf rd len len' λ α é N₁ «N» S! S? N%".split()
def trivia():
    P = {}; O = {" ": " ", "\n": "\n"}
    X = [G + "a + b\n" + M, "def f (a : UInt64) : UInt64 := a + 1\n" + G + "let c := f a; c - b\n" + M, "def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l n (a + 1)\n" + G + "match l 3 a with\n  | 3 => b\n  | _ => a\n" + M, "structure Q where\n  x : UInt64\n  y : UInt64\ninductive C where\n  | red | blue\nderiving DecidableEq\n" + G + "let p : Q := ⟨a, b⟩\n  let c := C.red\n  if c == .red then p.x else p.y\n" + M]
    for b in X:
        m = toks(b); E = {0, len(b)} | {x.start() for x in m} | {x.end() for x in m}
        for t in TRIV:
            for i in E:
                for l in ("", " ", "\n"):
                    for r in ("", " ", "\n"): P.setdefault(b[:i] + l + t + r + b[i:], repr(t))
    Y = [G + "a + b\n", "def f (a : UInt64) : UInt64 := a + 1\n" + G + "f a\n"]
    for t in TRIV:
        for u in TRIV:
            for s in (" ", "\n"): P.setdefault(f"{t}{s}{u}\n{Y[0]}{M}", repr((t, u))); P.setdefault(f"{Y[0]}{t}{s}{u}\n{M}", repr((t, u, "between"))); P.setdefault(f"{Y[0]}{M}{t}{s}{u}", repr((t, u, "at the end")))
    for a in NAMES:
        for z in NAMES if a in ("S", "Int8", "N") else (a, "", a + "x", a[:-1], a.swapcase()):
            for w in ("section", "namespace"):
                for g in (" ", "  ", "\n", " /- c -/ ", "\t", "\r\n"): P.setdefault(f"{w}{g}{a}\ndef f (a : UInt64) : UInt64 := a + 1\nend{g}{z}\n{Y[0]}{M}", f"{w} {a} end {z}"); P.setdefault(f"{Y[0]}{w}{g}{a}\nend{g}{z}\n{M}", f"{w} {a} end {z}")
                P.setdefault(f"{w} {a}\ndef f (a : UInt64) : UInt64 := a + 1\nend {z}\n{G}{a}.f a\n{M}", f"{w} {a} end {z}, {a}.f"); P.setdefault(f"{w} {a}\n{Y[1]}end {z}\n{M}", f"{w} {a}, g used behind"); P.setdefault(f"{w} {a}\n{Y[1]}{M}end {z}\n", f"{w} {a} around")
                for g in ("\r", "\t", " ", "  ", "\r\n", "\n\r", " \r", "\r\r\n", "\x0b", "\x0c", "\u00a0", ";", "; ", " -- c", " /- c -/", "--", "/-- c -/", "~", "{", "|", "}", "`", "[", "\x7f", "é", "'", ".", ".x", " x", " 3", "\\", "«»"): P.setdefault(f"{w} {a}{g}\n{Y[1]}{M}end {a}\n", f"{w} {a} {g!r} behind the name"); P.setdefault(f"{w} {a}{g}{Y[1]}{M}end {a}\n", f"{w} {a} {g!r} and no line end"); P.setdefault(f"{w} {a}\n{Y[1]}{M}end {a}{g}\n", f"end {a} {g!r}"); P.setdefault(f"{w} {a}\n{Y[1]}{M}end {a}{g}", f"end {a} {g!r} at the end")
    return {p: n for p, n in P.items() if len(p) < 4000}
def spaces():
    P = {}
    for b in BASE["small"] + BASE["wide"]:
        m = toks(b)
        for x, y, z in zip(m, m[1:], m[2:] + [None]):
            if set(b[x.end():y.start()]) == {" "}:
                P.setdefault(b[:x.end()] + b[y.start():], x[0] + y[0])
                if z and set(b[y.end():z.start()]) == {" "}: P.setdefault(b[:x.end()] + y[0] + b[z.start():], x[0] + y[0] + z[0])
    return P
def numbers():
    A = "0123789xXbBoOeE._afF-'"; L = [s for k in (1, 2, 3) for s in map("".join, itertools.product(A, repeat=k))] + [s for s in map("".join, itertools.product("019xXbBoOeE._aF", repeat=4)) if s[0] in "019"]
    return {c % s + M: s for s in L for c in (G + "a + %s\n", G + "match a with | %s => 1 | _ => 2\n", G + "if a == %sthen a else 1\n", G + "let e := a; %s + a\n", G + "let c := %s\n  c\n")}
def ops():
    """every two binary operators in a row, three of a smaller set, with ¬ ! ~~~ and with brackets, as a value, a condition, an operand"""
    O = "+ - * / % &&& ||| ^^^ <<< >>> < > ≤ ≥ <= >= == != = ≠ && || ∧ ∨ ^ <| |> :: ++".split(); S = "+ - % &&& ||| <<< < ≤ == != = && || ∧ ∨".split(); P = {}
    E = [(f"a {o} b {p} c", (o, p)) for o in O for p in O] + [(f"a {o} b {p} c {q} a", (o, p, q)) for o in S for p in S for q in S]
    E += [(t.format(o, p), (t, o, p)) for o in S for p in S for t in ("(a {} b) {} c", "a {} (b {} c)", "¬ a {} b {} c", "!a {} b {} c", "a {} ¬ b {} c", "a {} !b {} c", "¬ (a {} b) {} c", "!(a {} b) {} c", "~~~a {} b {} c", "a {} ~~~b {} c", "(a {} b {} c)", "((a {} b)) {} c", "(a) {} (b) {} (c)")]
    E += [(t.format(o, p, q), (t, o, p, q)) for o in ("<", "==", "=", "≠", "≤") for p in ("∧", "∨", "&&", "||", "==", "=", "!=") for q in ("<", "==", "=", "≠", "!=") for t in ("a {} b {} b {} c", "(a {} b) {} b {} c", "a {} b {} (b {} c)", "¬ a {} b {} b {} c", "a {} b {} ¬ b {} c", "!a {} b {} b {} c", "a {} b {} !b {} c", "(¬ a {} b) {} (¬ b {} c)", "a {} b {} !(b {} c)", "decide (a {} b) {} b {} c", "a {} b {} true {} c", "a {} b {} b {} c ∧ a < c", "a {} b {} b {} c ∨ a < c", "a {} b {} b {} c && a < c", "a {} b {} b {} c || a < c", "a < c ∧ a {} b {} b {} c", "a < c || a {} b {} b {} c")]
    for e, w in E:
        for c in ("{}", "if {} then 1 else 2", "if ({}) then 1 else 2", "let d := {}; d", "let d := {}; if d then 1 else 2", "if (if a < 3 then {} else a == b) then 1 else 2", "max ({}) b"): P[G + "let c := a * 7 + 3; " + c.format(e) + "\n" + M] = w
    return P
def deep():
    """1 to 130 brackets, ifs, matches, lets inside each other: nano keeps the depth in one number or on a stack of its own.
    Known: the compiler stops (status -1, no code) from 33 nested matches on, 32 compile; it counts matches and types over the whole program: limits.py, Testing/notes/COMPILER_LIMITS.md"""
    P = {}; S = "structure Q where\n  x : UInt64\n  y : UInt64\n"; Z = "def f (a : UInt64) : UInt64 := a + 1\n"
    F = [("(", ")", "a", "{}"), ("(a + ", ")", "b", "{}"), ("(b - ", ")", "a", "{}"), ("(", " - b)", "a", "{}"), ("f (", ")", "a", "{}"), ("max a (", ")", "b", "{}"), ("~~~(", ")", "a", "{}"), ("if a < b then ", " else b", "1", "{}"), ("if a < b then b else ", "", "1", "{}"), ("(if a < b then b else ", ")", "1", "{}"), ("if (if a < b then a else ", ") == b then 1 else 2", "3", "{}"),
         ("let c := ", "; c + a", "b", "{}"), ("let c := a; ", "", "c", "{}"), ("(let c := a; ", ")", "c", "{}"), ("match a with | 3 => 1 | _ => ", "", "b", "{}"), ("(match a with | 3 => 1 | _ => ", ")", "b", "{}"), ("match a with | 3 => (", ") | _ => 2", "b", "{}"), ("match (", ") with | 3 => 1 | _ => 2", "b", "{}"),
         ("(", ")", "a < b", "if {} then 1 else 2"), ("¬ (", ")", "a < b", "if {} then 1 else 2"), ("!(", ")", "a == b", "if {} then 1 else 2"), ("(a < b ∧ ", ")", "a < 3", "if {} then 1 else 2"), ("(a == b || ", ")", "a == 3", "if {} then 1 else 2"), ("(", " ∨ a = b)", "a < 3", "if {} then 1 else 2"), ("(", " && a == b)", "a == 3", "if {} then 1 else 2"),
         ("a == b || ", "", "a == 3", "if {} then 1 else 2"), ("a < b ∧ ", "", "a < 3", "if {} then 1 else 2"), ("¬ ", "", "a < b", "if {} then 1 else 2"), ("!", "", "(a == b)", "if {} then 1 else 2"), ("if a < b then a < 3 else ", "", "a == 5", "if ({}) then 1 else 2"), ("(⟨", ", b⟩ : Q).x", "a", "{}"), ("({ x := ", ", y := b } : Q).x", "a", "{}"), ("(", ", b).1", "a", "{}"), ("a + ", "", "b", "{}"), ("a - ", "", "b", "{}"), ("a |> ", "", "f", "{}")]
    for l, r, m, c in F:
        for n in [*range(1, 40), 60, 62, 63, 64, 65, 66, 100, 126, 127, 128, 129, 130]:
            e = c.format(l * n + m + r * n); P[(S if "Q)" in e else "") + (Z if "f" in re.findall(r"[a-z]+", l + m) else "") + G + e + "\n" + M] = (l, n)
            if n > 1: e = c.format(l * n + m + r * (n - 1)); P[(S if "Q)" in e else "") + (Z if "f" in re.findall(r"[a-z]+", l + m) else "") + G + e + "\n" + M] = (l, n, "one end missing"); e = c.format(l * (n - 1) + m + r * n); P[(S if "Q)" in e else "") + (Z if "f" in re.findall(r"[a-z]+", l + m) else "") + G + e + "\n" + M] = (l, n, "one end too many")
    return P
def arms():
    """match: every pattern of a list in each arm, also with `|` between two, for one value, a pair, two values; of UInt64, Nat, Bool, enum, Option, sum, structure"""
    P = {}; T = "inductive K where\n  | red | blue | green\nderiving DecidableEq\ninductive U where\n  | no | one (x : UInt64) | two (x y : UInt64)\nstructure Q where\n  x : UInt64\n  y : UInt64\n"
    A = "0 1 3 _ c 0x3 03 3_0 1_ -1 (3) (_) (c) 3|1 .red K.red .blue K.blue red .green true false .true Bool.true none .none some .some (some(c)) some(3) .no .one .two .no(c) one ⟨c,d⟩ (c,d) (3,d) {x:=c} n+1 n+2 1+n (n+1) c.x U.no '3' \"3\" 256 18446744073709551615 18446744073709551616 1+2 a 3+a then =>".split() + ["some c", ".some c", "some _", "some 3", ".one c", "U.one c", ".one _", ".one 3", ".two c d", ".two c", ".two c c", ".two _ _", "U.two c 3", "some c d", ".one (c)", ".one c d", "", "some (some c)", "Q.mk c d", ".mk c d", "c@3", "c : UInt64", "3 "]
    V = {"a": "3 _ c", "(a % 4).toNat": "0 _ c n+1", "a.toNat": "0 _ n+1", "(a == b)": "true false _", "(if a < b then K.red else K.blue)": ".red .blue _", "(if a < b then some a else none)": "none|some c|_", "(if a < b then U.one a else U.no)": ".no|.one c|_", "(⟨a, b⟩ : Q)": "⟨c,d⟩|_", "(a, b)": "(3,3)|(c,d)|_"}
    for v, g in V.items():
        g = g.split("|") if "|" in g else g.split()
        for l in ("let t := " + v + "; match t with", "match " + v + " with"):
            for p in A:
                n = "c" if re.search(r"\bc\b", p) else "1"
                for q in g:
                    for k in (f"| {p} => {n} | {q} => 2", f"| {q} => 1 | {p} => {n} + 1", f"| {q} | {p} => 1 | _ => 2", f"| {p} | {q} => 1 | _ => 2", f"| {q} => 1 | {p} | _ => 2", f"| {q} => 1 | {p} => 2 | _ => 3", f"| {q} => 1 | _ | {p} => 2", f"| {p} => 1"): P[T + G + l + " " + k + "\n" + M] = (v, p, q)
    W = "0 3 _ c d 3|1 true .red none (c) 0x3 n+1 -1 some then => |".split() + ["", ".one c", "some c", "c, d", "(3"]
    for h in ("match a, b with", "match a, b, a with", "match (a, b) with", "match a with", "match (a) , (b) with", "match a b with", "match a, with", "match , a with"):
        for p in W:
            for q in W:
                for k in (f"| {p}, {q} => 1 | _, _ => 2", f"| 3, 3 => 5 | {p}, {q} => 1", f"| 3, c => 5 | {p}, {q} => 1 | _, _ => 2", f"| c, 3 => 5 | {p}, {q} => 1", f"| 3, 1 | {p}, {q} => 1 | _, _ => 2", f"| {p}, {q} => 1", f"| {p}, {q} => 1 | _ => 2", f"| 3, 1 => 1 | 4, 1 => 2 | {p}, {q} => 3 | _, _ => 4"): P[G + h + " " + k + "\n" + M] = (h, p, q)
    for i in range(8):   # two numbers that differ in one byte: the same pattern or not?
        for x in (0, 1, 3, 255, 2 ** 63 + 5):
            y = x ^ 1 << 8 * i
            for h, k in (("match a with", f"| {x} => 1 | {y} => 2 | _ => 3"), ("match a with", f"| {x} | {y} => 1 | _ => 3"), ("match a, b with", f"| {x}, 1 => 1 | {y}, 1 => 2 | _, _ => 3"), ("match a, b with", f"| 1, {x} => 1 | 1, {y} => 2 | _, _ => 3"), ("match a, b with", f"| {x}, {y} => 1 | {y}, {x} => 2 | _, _ => 3"), ("match a, b with", f"| {x}, 3 => 1 | {y}, c => c | _, _ => 3"), ("match a, b with", f"| 3, {x} => 1 | c, {y} => c | _, _ => 3"), ("match a, b with", f"| {x}, 1 | {y}, 1 => 1 | _, _ => 3"), ("match a, b with", f"| {x}, 1 => 1 | {x}, 1 => 2 | _, _ => 3"), ("match a.toNat with", f"| {x} => 1 | {y} => 2 | _ => 3")):
                for z in ("a", f"(a + {y})", f"(a * {1 << 8 * i})"): P[G + h.replace("match a", "match " + z) + " " + k + "\n" + M] = ("byte", i, x)
    for p in W:   # an equation of a loop
        for q in W:
            for k in (f"  | {p}, {q} => a\n  | n + 1, a => f n (a * 3 + 1)", f"  | 0, a => a\n  | {p}, {q} => f n (a * 3 + 1)", f"  | 0, 3 => 7\n  | {p}, {q} => a\n  | n + 1, a => f n (a * 3 + 1)", f"  | {p}, {q} => 1"): P["def f : Nat → UInt64 → UInt64\n" + k + "\n" + G + "f 5 a + b\n" + M] = ("loop", p, q)
    return P
TD = "structure Q where\n  x : UInt64\n  y : UInt64\ninductive K where\n  | red | blue\nderiving DecidableEq\ninductive U where\n  | no | one (x : UInt64)\n"
def typed(TY, V):
    """every type of TY at every place of a type, with every value of V there"""
    P = {}; U = {"UInt64": "z + b", "Bool": "if z then 1 else 2", "Option UInt64": "match z with | none => 1 | some c => c", "Nat": "l z a", "Buf": "bsize z", "List UInt8": "len z + rd z 0", "Bytes": "len z + rd z 1", "Q": "z.x", "K": "match z with | .red => 1 | .blue => 2", "U": "match z with | .no => 1 | .one c => c"}
    U = {**U, "UInt64 × UInt64": "let (c, d) := z; c - d", "Option Bool": "match z with | none => 1 | some c => if c then 2 else 3"}; L = "def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l n (a + 1)\n"
    for t in TY:
        u = [U.get(t.strip("()"), "b"), "b", "z + b"] + (["len z", "bsize z", "match z with | [] => 1 | c :: d => 2"] if t in ("Bytes", "List UInt8", "Buf") else [])
        for v in V:
            for e in dict.fromkeys(u):
                for p in ("def f (a b : UInt64) : {t} := {v}\n@let z := f a b; {e}", "def f (a b : UInt64) : {t} := {v}\n@let z : {t} := f a b; {e}", "def f (z : {t}) (a b : UInt64) : UInt64 := {e}\n@f ({v}) a b", "def f (a b : UInt64) (z : {t}) : UInt64 := {e}\n@f a b ({v})", "@let z : {t} := {v}; {e}", "@let z : {t} := {v}\n  {e}", "@let z := ({v} : {t}); {e}", "@have z : {t} := {v}; {e}", "@let z : {t} := if a < b then {v} else {v}; {e}", "@let z : {t} := match a with | 3 => {v} | _ => {v}; {e}",
                 "structure R where\n  z : {t}\n  w : UInt64\n@let r : R := ⟨{v}, a⟩; let z := r.z; {e}", "structure R where\n  w : UInt64\n  z : {t}\ndef f (r : R) (a b : UInt64) : UInt64 := let z := r.z; {e}\n@f {{ w := a, z := {v} }} a b", "structure R where\n  (w : UInt64)\n  (z : {t})\n@let r : R := ⟨a, {v}⟩; let z := r.z; {e}", "inductive R where\n  | p | q (z : {t})\ndef f (a b : UInt64) : R := if a < 3 then .p else .q ({v})\n@match f a b with | .p => 7 | .q z => {e}",
                 "def f (a b : UInt64) : Option ({t}) := if a < 3 then none else some ({v})\n@match f a b with | none => 7 | some z => {e}", "def f (a b : UInt64) : {t} × UInt64 := ({v}, a)\n@let (z, w) := f a b; {e}", "def f (a b : UInt64) : UInt64 × {t} := (a, {v})\n@let (w, z) := f a b; {e}", "def h : Nat → {t} → UInt64 → UInt64 → UInt64\n  | 0, z, a, b => {e}\n  | n + 1, z, a, b => h n z (a + 1) b\n@h 3 ({v}) a b", "def f : {t} → UInt64 := fun z => let a := 5; let b := 6; {e}\n@f ({v})", "def f (z w : {t}) (a b : UInt64) : UInt64 := {e}\n@f ({v}) ({v}) a b"):
                    if "{e}" in p or e == u[0]: d, g = p.format(t=t, v=v, e=e).split("@"); P[TD + (L if "l z a" in e else "") + d + G + "\n  " + g + "\n" + M] = (t, v, e)
    return P
def types():
    return typed("UInt64|Bool|Nat|Buf|K|Q|U|Option UInt64|Option Bool|Option K|Option Q|Option (Option UInt64)|Option Nat|Option Buf|Option (List UInt8)|Option|UInt64 × UInt64|UInt64 × Bool|Nat × UInt64|UInt64 × UInt64 × UInt64|(UInt64)|(UInt64 × UInt64)|List UInt8|List UInt64|List Bool|List|UInt8|Int|String|Char|Unit|Type|Prop|UInt64 → UInt64|Q × K|R|_|3|a|UInt64 UInt64|Option UInt64 UInt64|Option Option UInt64|Option Nat Nat|(Option) UInt64|Option.UInt64|{t}".split("|")[:-1], "a|3|3 - 5|true|a < b|a == b|[]|i|bnew|bpush bnew a|some a|some 3|none|K.red|.red|(a, b)|⟨a, b⟩|{ x := a, y := b }|.no|.one a|put [] a|a.toNat|0|-1".split("|"))
def newbytes():
    """`Bytes`, a new word and a new type: as a type in every place, beside `List UInt8`, as a name of every kind, in names that begin or end with it"""
    assert "Bytes" in open(H + "/Pre.lean").read(), "the prelude Pre.lean has no Bytes yet"
    B = "Bytes|List UInt8|Buf|Option Bytes|Option (List UInt8)|Bytes × UInt64|Bytes × List UInt8|(Bytes)|List Bytes|Bytes UInt8|Bytes.x|_root_.Bytes|bytes|Bytes'|Bytes_|BytesX".split("|"); V = "[]|put [] a|put (put [] a) b|i|bnew|bpush bnew a|a|3|none|some []|some (put [] a)|([], a)|([], [])|(put [] a : Bytes)|(put [] a : List UInt8)|Bytes|[a]|[3]|put (put [] a : Bytes) b|if a < b then [] else put [] a".split("|")
    P = typed(B, V); E = G + "a + b\n" + M; I = "structure Q where\n  x : UInt64\n  y : UInt64\n"
    for w in "Bytes Bytes' Bytes1 Bytess Byte bytes BYTES ByteS _Bytes Bytes_ B Bytes.x x.Bytes MyBytes Bytesq".split():   # as a name; where it is the type, too
        for t in ("UInt64", "Bytes", "List UInt8"):
            for d in ("def {w} (x : {t}) : UInt64 := 3", "def {w} : {t} := {z}", "def f ({w} : {t}) : UInt64 := 3", "def f ({w} : {t}) (c : {w}) : UInt64 := 3", "def f (x : {t}) : UInt64 := let {w} := x; let c : {t} := {w}; 3", "def f (x : {t}) : UInt64 := let {w} := x; let {w} : {t} := x; 3", "structure {w} where\n  x : {t}", "structure R where\n  {w} : {t}", "structure R where\n  {w} : {t}\n  y : Bytes", "inductive {w} where\n  | red | blue\nderiving DecidableEq\ndef f (x : {w}) : UInt64 := match x with | .red => 1 | .blue => 2", "inductive {w} where\n  | no | one (x : {t})",
                "inductive R where\n  | {w} | blue\nderiving DecidableEq", "inductive R where\n  | {w} (x : {t}) | blue", "abbrev {w} := {t}", "abbrev {w} := {t}\ndef f (x : {w}) : {t} := x", "def {w} : Nat → {t} → {t}\n  | 0, a => a\n  | n + 1, a => {w} n a", "section {w}\ndef f (x : {t}) : UInt64 := 3\nend {w}", "namespace {w}\ndef f (x : {t}) : UInt64 := 3\nend {w}", "structure {w} where\n  x : UInt64\ndef f (x : {t}) : {t} := x", "def f (x : Option {t}) : UInt64 := match x with | none => 1 | some {w} => 3", "def f (x : {t} × {t}) : UInt64 := let ({w}, d) := x; 3", "def f : {t} → UInt64 := fun {w} => 3"):
                P[d.format(w=w, t=t, z="3" if t == "UInt64" else "[]") + "\n" + E] = (w, t)
    for b in BASE["small"] + BASE["wide"]:   # for `List UInt8`, every subset of the first places; and as one more word anywhere
        k = [x.start() for x in re.finditer("List UInt8", b)][:4]
        for q in itertools.product((0, 1), repeat=len(k)):
            t = b
            for s, u in reversed(list(zip(k, q))): t = t[:s] + ("Bytes" if u else "List UInt8") + t[s + 10:]
            P[t] = "mixed"
        for x in toks(b): a, z = x.span(); P.setdefault(b[:a] + "Bytes" + b[z:], ("for", x[0])); P.setdefault(b[:a] + "Bytes " + b[a:], ("in front of", x[0])); P.setdefault(b[:z] + ".Bytes" + b[z:], ("behind", x[0]))
    return {p: w for p, w in P.items() if "Bytes" in p or "abbrev" in p}
def built():
    """`rd`, `len`, `len'` on lists that the program built (words above 255) and on the input: both words for the type, both kinds of parameter, one list or two, exchanged in a loop, out of fields, results, pairs"""
    P = {}; T = ("Bytes", "List UInt8"); H1 = "def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l n (a + 1)\nstructure S where\n  l : {t}\n  n : UInt64\ndef mk (a b : UInt64) : {u} := put (put (put [] (a + 256)) (b * 257)) 65535\ndef lp : Nat → Bytes → UInt64 → {t}\n  | 0, o, _ => o\n  | n + 1, o, a => lp n (put o (a * 300 + 511)) (a + 1)\ndef pr (a b : UInt64) : {u} × UInt64 := (mk b a, a)\n"
    E = "rd {o} 0|rd {o} 0 >>> 1|rd {o} 1 >>> 4|len {o}|rd {o} (len {o} - 1)|rd {o} (rd {o} 0)|rd {o} 256 + 1|rd {o} 0xffffffffffffffff + 1|rd {o} 4294967296 + 1|if rd {o} 0 == 44 then 1 else 2|if rd {o} 0 < rd {o} 1 then 1 else 2|if len {o} < 2 then rd {o} 0 / 2 else 9|l (len' {o}) 0|l (len' {o} + 1) (rd {o} 0)|rd {o} 0 * 257 / 16|(rd {o} 2 ^^^ 511) >>> 1|bget (bpush bnew (rd {o} 2)) 0 >>> 2|rd (put {o} (rd {o} 0 >>> 1)) (len {o})|len (put {o} 7)|let q := {o}; rd q 2 >>> 1|let q := put {o} 511; rd q 0 + rd {o} 0 >>> 1|match rd {o} 0 with | 44 => 1 | 255 => 2 | 0 => 3 | _ => 4|let (c, d) := (rd {o} 0, len {o}); c >>> 1 + d|bget {o} 0|bsize {o}|rd {o} (l 0 1)".split("|")
    A = "i|[]|put [] 300|mk a b|lp 3 [] a|lp 2 (mk a b) b|s.l|q|z|if a < b then q else s.l|if a < b then i else q|put i 300|(q)|if a < 3 then i else i".split("|")
    D = "let s : S := {{ l := mk b a, n := 5 }}; let q := put (put [] 1023) (a ||| 512); let (z, w) := pr a b; "; R = "let r := {c}; put (put (put [] r) (r >>> 8)) 3"
    def add(d, c, w, t="List UInt8", u="Bytes", mt="List UInt8", mu="List UInt8"): P[H1.format(t=t, u=u) + d + f"def m (i : {mt}) : {mu} :=\n  let a := rd i 0; let b := rd i 1; " + D.replace("{{", "{").replace("}}", "}") + c + "\n"] = w
    for e in E:
        for a in A:
            add("", R.format(c=e.format(o=f"({a})")), (e, a), *T); add("", R.format(c=e.format(o=a)), (e, a, "bare"), T[1], T[0], T[0], T[0])
            for k, t in enumerate(T):
                g = e.format(o="o"); n = (e, a, t)
                add(f"def f (o : {t}) : UInt64 := {g}\n", R.format(c=f"f ({a})"), n, *T); add(f"def f (k : UInt64) (o : {t}) : UInt64 := {g}\n", R.format(c=f"f 3 ({a})"), n, *T[::-1], T[k], T[1 - k])
                add(f"def f : {t} → UInt64 := fun o => {g}\n", R.format(c=f"f ({a})"), n); add(f"def f : Nat → {t} → UInt64 → UInt64\n  | 0, o, k => k + ({g})\n  | n + 1, o, k => f n o (k + rd o 0)\n", R.format(c=f"f 3 ({a}) 1"), n)
                add(f"structure V where\n  k : UInt64\n  o : {t}\ndef f (p : V) : UInt64 := let o := p.o; {g}\n", "let p : V := { k := a, o := " + a + " }; " + R.format(c="f p"), n); add(f"def f (o : {t}) : UInt64 := {g}\n", R.format(c=f"f ({a}) + f i"), n + ("and the input",)); add(f"def f (o : {t}) : UInt64 := {g}\n", R.format(c=f"f ({a}) + f q"), n + ("and built",))
    B = "rd x 0 + rd o 0 * 3 >>> 1|len x * 16 + len o|rd x (rd o 0) + 1|rd o (rd x 0) + 1|if rd x 0 == rd o 0 then 1 else 2|let x := o; rd x 0 >>> 1|let o := x; rd o 0 >>> 1|let y := if len x < len o then x else o; rd y 0 >>> 1 + len y|rd (put x (rd o 0)) 0|rd (put o (rd x 0)) 0 >>> 1|l (len' x + len' o) 0".split("|")
    for b in B:
        for (t, u), a, c in itertools.product(itertools.product(T, T), A, A):
            n = (b, t, u, a, c); add(f"def f (x : {t}) (o : {u}) : UInt64 := {b}\n", R.format(c=f"f ({a}) ({c})"), n)
            if a in ("i", "mk a b", "s.l") and c in ("i", "q", "z", "lp 3 [] a"):
                add(f"def f (o : {u}) (x : {t}) : UInt64 := {b}\n", R.format(c=f"f ({c}) ({a})"), n + ("back",), u, t); add(f"def f (k : UInt64) (x : {t}) (j : Buf) (o : {u}) : UInt64 := {b}\n", R.format(c=f"f a ({a}) bnew ({c})"), n); add(f"def f (x o : {t}) : UInt64 := {b}\n", R.format(c=f"f ({a}) ({c})"), n)
                for j, w in (("x o", "straight"), ("o x", "exchanged"), ("x x", "one"), ("(put x 300) o", "put"), ("o (put o 300)", "both")): add(f"def f : Nat → {t} → {u} → UInt64 → UInt64\n  | 0, x, o, k => k + ({b})\n  | n + 1, x, o, k => f n {j} (k + rd x 0)\n", R.format(c=f"f 3 ({a}) ({c}) 1"), n + (w,))
                for r in ("x", "o", "put o (rd x 0 >>> 1)", "put x (rd o 0 >>> 1)", "if rd x 0 < rd o 0 then x else o", "if len x < 3 then put o 511 else o"):
                    for y in T: add(f"def f (x : {t}) (o : {u}) : {y} := {r}\n", f"let r := f ({a}) ({c}); let k := rd r 0; put (put r (k >>> 1)) (len r)", (r, t, u, y, a, c)); add(f"def f (x : {t}) (o : {u}) : {y} := {r}\n", f"f ({a}) ({c})", (r, t, u, y, a, c, "result"), t, u, y, u)
    for h in ("def m (x : {t}) : {u} := {v}", "def m : {t} → {u} := fun x => {v}", "def m (Bytes : {t}) : {u} := {w}", "def m (x : {t}) (y : {u}) : {u} := {v}", "private def m (x : {t}) : {u} := {v}", "def m (x : {t}) : {u} :=\n  let x : {u} := x; {v}", "def g (x : {t}) : {u} := {v}\ndef m (x : {u}) : {t} := g x", "def g (x : {t}) : {u} := {v}\ndef m (x : {u}) : {t} := g (put [] 511)", "def g (m : {t}) : {u} := m\ndef m (x : {u}) : {t} := g x", "def m' (x : {t}) : {u} := {v}\ndef m (x : {t}) : {u} := m' (put [] 300)", "def m1 (x : {t}) : {u} := {v}\ndef m (x : {t}) : {u} := m1 x", "namespace A\ndef m (x : {t}) : {u} := {v}\nend A\ndef m (x : {t}) : {u} := A.m (put [] 300)", "namespace A\ndef m (x : {t}) : {u} := {v}\nend A\ndef m (x : {t}) : {u} := A.m x", "def K.m (x : {t}) : {u} := {v}\ndef m (x : {t}) : {u} := K.m (put [] 300)", "section\ndef m (x : {t}) : {u} := {v}\nend"):
        for v in ("x", "put [] (rd x 0 >>> 1)", "put [] (len x)", "put x 300", "[]", "let o := put [] 300; put o (rd o 0 >>> 1 + rd x 0)", "if len x < 3 then [] else put [] (rd x (len x - 1))"):
            for t, u in itertools.product(T, T): P[h.format(t=t, u=u, v=v, w=re.sub(r"\bx\b", "Bytes", v)) + "\n"] = ("m", h, v)
    return P
def auto():
    """names that Lean makes itself for a type (`rec`, `casesOn`, `noConfusion`), as field, constructor, def beside the type; numbers after a dot"""
    P = {}; N = "rec recOn casesOn brecOn below ndrec binductionOn noConfusion noConfusionType noConfusionEnum ctorIdx toCtorIdx ctorElim ctorElimType ctorE ctorI ctorIx mk mk1 mk' inj injEq sizeOf_spec ofNat ofNat_ctorIdx toNat ext ext_iff eta red elim x default repr decEq instDecidableEq instDecidableEqK instReprK match_1 _size _sizeOf_1 _sizeOf _unsafe_rec eq_1 eq_def induct proof_1 _proof_1 casesOnq cases caseso rec1 recO noConf noCo noCon noConfusio fst snd val".split()
    for n in N:
        for d, u in (("inductive K where\n  | {n} | blue\nderiving DecidableEq", "let k : K := if a < 3 then .{n} else .blue; if k == .{n} then 1 else 2"), ("inductive K where\n  | blue | {n}\nderiving DecidableEq", "let k : K := if a < 3 then .{n} else .blue; match k with | .{n} => 1 | .blue => 2"), ("inductive K where\n  | {n} (x : UInt64) | blue", "let k : K := if a < 3 then .{n} a else .blue; match k with | .{n} c => c | .blue => 2"), ("structure K where\n  {n} : UInt64\n  y : UInt64", "let k : K := ⟨a, b⟩; k.{n} - k.y"), ("structure K where\n  {n} : UInt64\n  y : UInt64", "let k : K := {{ {n} := a, y := b }}; k.{n} - k.y"),
            ("structure K where\n  y : UInt64\ndef K.{n} (p : K) : UInt64 := p.y", "a"), ("structure K where\n  y : UInt64\ndef K.{n} (p : K) : UInt64 := p.y", "let k : K := ⟨a⟩; k.{n}"), ("inductive K where\n  | red | blue\nderiving DecidableEq\ndef K.{n} (k : K) : UInt64 := 3", "a"), ("def K.{n} (k : UInt64) : UInt64 := 3\ninductive K where\n  | red | blue\nderiving DecidableEq", "a"), ("structure K where\n  y : UInt64", "let k : K := ⟨a⟩; k.{n}"), ("structure K where\n  y : UInt64", "let k : K := K.{n} a; k.y"), ("def {n} (k : UInt64) : UInt64 := k + 1", "{n} a"), ("structure {n} where\n  y : UInt64", "let k : {n} := ⟨a⟩; k.y")): P[d.format(n=n) + "\n" + G + u.format(n=n) + "\n" + M] = n
    S = "structure Q where\n  x : UInt64\n  y : UInt64\nstructure R where\n  q : Q\n  z : UInt64\n"
    for n in "0 1 2 3 4 8 9 10 11 12 01 00 1_ 0x1 1x x1 17 256 257 258 65537 4294967297 18446744073709551617 1.1 1.2 2.1 1.3 1.0 1.x 1.10 q.1 q.2 q.0 q.3 1. .1".split():
        for w in ("(p : Q)", "(p : R)", "(p : UInt64 × UInt64)", "(p : UInt64 × UInt64 × UInt64)", "(p : (UInt64 × UInt64) × UInt64)", "(p : UInt64)", "(p : Option UInt64)", "(p : List UInt8)"):
            for e in ("p.{n}", "p.{n} + 1", "(p).{n}", "p .{n}", "p. {n}", "if p.{n} == 3 then 1 else 2"): P[S + f"def f {w} : UInt64 := " + e.format(n=n) + "\n" + G + "a\n" + M] = (n, w)
    return P
def big():
    """the constructs of limits.py around the size where the compiler refuses or stops"""
    import limits; P = {}
    for k, f in limits.C.items():
        for n in [*range(1, 70), 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 246, 247, 248, 249, 250, 251, 252, 254, 255, 256, 257, 300, 512]:
            t = f(n)
            if len(t) < 40000: P[t] = (k, n)
    return P
def chars(n, seed):
    C = [chr(i) for i in range(32, 127)] + ["\n", "\t", "\r", "\n  ", "→", "×", "λ", "≤", "≥", "≠", "∧", "∨", "¬", "⟨", "⟩", "↦", "«", "»", "·", "∣", "∘", "←", "⁻¹", "₁", "α", "é", "\u00a0", "--", "/-", "-/", "<-", "=>", ":=", "..", ".1", "()", "{}", "[]", "_"]
    P = {}; R = random.Random(seed); S = [b for b in BASE["small"] + BASE["wide"] if len(b) < 700]
    while len(P) < n:
        b = R.choice(S); i = R.randrange(len(b)); k = R.random(); c = R.choice(C)
        if k < .4: P.setdefault(b[:i] + c + b[i:], "in: " + c)
        elif k < .75: P.setdefault(b[:i] + c + b[i + 1:], b[i] + " to " + c)
        elif k < .9: j = i + R.choice([1, 1, 1, 2, 3]); P.setdefault(b[:i] + b[j:], "out: " + b[i:j])
        else: P.setdefault(b[:i] + b[i:i + 2][::-1] + b[i + 2:], "exchanged")
    return P
def clash():
    D = ["", "def X (x : UInt64) : UInt64 := x + 5", "def X (x y : UInt64) : UInt64 := x * 2 + y", "def X : UInt64 := 7", "private def X (x : UInt64) : UInt64 := x + 6", "def X : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => X n (x + 3)", "def X : UInt64 → UInt64 := fun X => X + 4", "structure X where\n  x : UInt64\n  y : UInt64", "structure X where\n  X : UInt64\n  y : UInt64", "structure Q where\n  X : UInt64\n  y : UInt64", "structure Q where\n  x : UInt64\n  X : UInt64",
     "inductive X where\n  | red | blue\nderiving DecidableEq", "inductive X where\n  | X | blue\nderiving DecidableEq", "inductive K where\n  | X | blue\nderiving DecidableEq", "inductive K where\n  | red | X\nderiving DecidableEq", "inductive K where\n  | X (x : UInt64) | blue", "inductive K where\n  | red (X : UInt64) | blue", "inductive X where\n  | X (X : UInt64) | blue",
     "section X\nend X", "namespace X\nend X", "namespace X\ndef X (x : UInt64) : UInt64 := x + 8\nend X", "namespace X\ndef f (x : UInt64) : UInt64 := x + 9\nend X", "namespace N\ndef X (x : UInt64) : UInt64 := x + 10\nend N", "namespace X\nstructure Q where\n  x : UInt64\n  y : UInt64\nend X", "namespace X\ninductive K where\n  | red | blue\nderiving DecidableEq\nend X", "def X.x (x : UInt64) : UInt64 := x + 11", "def Q.X (x : UInt64) : UInt64 := x + 12", "def K.X (x : UInt64) : UInt64 := x + 13"]
    U = ["X a", "X a b", "X", "X 3 a", "X.X a", "X.f a", "N.X a", "X.x a", "Q.X a", "K.X a", "X + a", "_root_.X a", "let X := a + 1; X + b", "let X := X a; X + b", "let X := a; X b", "let X := X a; X b", "let p : X := ⟨a, b⟩; p.x", "let p : X := ⟨a, b⟩; p.X", "let p : Q := ⟨a, b⟩; p.X", "let X : Q := ⟨a, b⟩; X.X", "let X : X := ⟨a, b⟩; X.x", "let X : X := ⟨a, b⟩; X.y - a", "let X : Q := ⟨a, b⟩; X.y", "let p : X.Q := ⟨a, b⟩; p.x", "let p : Q := ⟨a, b⟩; Q.X p",
     "let p : X := { X := a, y := b }; p.X", "let p : Q := { X := a, y := b }; let q := { p with X := X a }; q.X", "let c := X.red; if c == .red then a else b", "let c := X.X; if c == .X then a else b", "let c := K.X; if c == .X then a else b", "let c : K := .X; if c == K.X then a else b", "let X := K.X; if X == .X then a else b", "let X := K.X; if X == K.X then a else b", "let c := K.X a; match c with | .X X => X | .blue => b", "let c := K.X a; match c with | .X r => X r | .blue => b", "let c := K.red a; match c with | .red X => X | .blue => b", "let c := X.X a; match c with | .X X => X | .blue => b", "let c := K.X; match c with | .X => a | .blue => b", "let c := K.X; match c with | X => a | .blue => b", "let c := K.X; match c with | X => a", "let c := X.X; match c with | X.X => a | .blue => b",
     "match a with | 3 => 1 | X => X + 1", "match a with | X => X + 1", "match a with | X => X b", "let (X, y) := (a, b); X - y", "let (X, y) := (X a, b); X - y", "let (y, X) := (a, X b); X - y", "let (X, X) := (a, b); X", "let o := some a; match o with | some X => X | none => b", "let o := some a; match o with | some y => X y | none => b", "let X := some a; match X with | some X => X | none => b", "let X : Nat := 3; if X == 3 then a else b", "let X : Nat := 3; let X := a; X + b", "let X := a; let X := X + 1; let X := X * 2; X", "if X a < X b then a else b", "let y := a; let X := y; let y := b; X - y", "have X := a + 1; X"]
    P = {}
    for d in D:
        for e in D if "N" not in d else [""]:
            for u in U:
                for f in ("X", "f", "red") if not e else ("X",):   # X itself, or a name of the other declarations
                    P.setdefault("\n".join(re.sub(r"\bX\b", f, x) for x in (d, e) if x) + "\n" + G + re.sub(r"\bX\b", f, u) + "\n" + M, (d, e, u))
        for u in U:
            for h in ("def g (X b : UInt64) : UInt64 := let a := X * 2; ", "def g (a X : UInt64) : UInt64 := let b := X + 3; "): P.setdefault(d + "\n" + h + u + "\n" + M, (d, h, u))
    return P
def cut():
    P = {}
    for b in RICH + BASE["small"] + BASE["wide"]:
        m = toks(b); d = b.rfind("def m")
        for x in m:
            P.setdefault(b[:x.end()], x[0]); P.setdefault(b[:x.start()], x[0])
            if x.end() < d: P.setdefault(b[:x.end()] + "\n" + b[d:], x[0] + ", driver")
    return P
def splice(n, seed):
    P = {}; R = random.Random(seed); S = [b for b in BASE["small"] + BASE["wide"] if len(b) < 900]; T = [toks(b) for b in S]
    while len(P) < n:
        i = R.randrange(len(S)); b, m = S[i], T[i]; k = R.randrange(len(m)); l = min(len(m) - 1, k + R.choice([0, 0, 1, 1, 2, 3, 5, 8, 11])); a, z = m[k].start(), m[l].end(); w = R.random()
        if w < .2: P.setdefault(b[:a] + b[z:], "out: " + b[a:z])
        elif w < .35: P.setdefault(b[:z] + " " + b[a:], "doubled: " + b[a:z])
        else:
            j = R.randrange(len(S)); c, q = S[j], T[j]
            E = [h for h, y in enumerate(q) if y[0] == m[k][0]] if R.random() < .6 else []; g = R.choice(E) if E else R.randrange(len(q)); h = min(len(q) - 1, g + R.choice([0, 1, 1, 2, 3, 5, 8, 11])); u = c[q[g].start():q[h].end()]; P.setdefault(b[:a] + u + " " + b[z:], b[a:z] + " to " + u)
    return P
def known():
    """what was wrong once, and the same in other places"""
    P = {}; F = "def f (a : UInt64) : UInt64 := if true then a else 1\n"; S = "structure Q where\n  x : UInt64\n  y : UInt64\n"
    for w in "= ≤ ≥ ≠ ¬ ∧ ∨ structure where Option true false Bool some none { ⟨ == + ! ( let match if _ .".split():
        for d in (f"def k : UInt64 → UInt64 := {w} a => a + 1\n", f"def k (b : UInt64) : UInt64 → UInt64 := {w} a => a + b\n" , f"def k : UInt64 → UInt64 := {w} | 3 => 1 | a => a\n"): P[d + G + ("k b a\n" if "(b" in d else "k a\n") + M] = "fun: " + w
        P[f"def k : UInt64 → UInt64 → UInt64 := fun a => {w} b => a - b\n" + G + "k a b\n" + M] = "2nd fun: " + w
    for w in ("x", "x y", "Bool", "red blue", "Bool x", "Option", "f"):
        for b in (F + G + "f a\n", G + "a + b\n", G + "let o : Option UInt64 := some a; match o with | none => 1 | some c => c\n", "inductive K where\n  | u | v\nderiving DecidableEq\n" + G + "let c := K.u; if c == .u then a else b\n", S + G + "let p : Q := ⟨a, b⟩; p.x\n", "private def h : Bool := true\n" + G + "if h then a else b\n"):
            for s in (" ", "\n"): P[w + s + b + M] = "in front: " + w; P[b + w + s + M] = "between: " + w; P[b + M + w + s] = "at the end: " + w
    for o in ("~~~", "-"):
        for x in (":=", "<", ">", "==", "=>", "<|", "|>", "&&&", "|||", "^^^", "<<<", ">>>", "+", "-", "*", "/", "%", "(", "|", "≤", "<=", ">=", "!=", ",", "then ", "!", "¬", "&&", "||", "~~~", ";"):
            for s in ("", " "):
                y = x + s + o
                for e in (f"let c {y}a; c + b", f"let c : UInt64 {y}a; c + b", f"if a {y}b then 1 else 2", f"if a < b {y}b then 1 else 2", f"a {y}b", f"match a with | 3 {y}b | _ => 1", f"max (a) ({y}b)", f"let (c, d) {y}(a, b); c", f"if a < b {y}a else b", f"let c := a{y}a; c", f"f {y}a"): P[F + G + e + "\n" + M] = y
                P[S + G + f"let p : Q := {{ x {y}a, y {y}b }}; p.x - p.y\n" + M] = y; P[f"def g (a b : UInt64) : UInt64 {y}a\n" + M] = y
    return P
def part(f, every=1, first=0):
    if f == "words": return words()
    if f == "notword":   # here a refusal is the mistake
        P = notword(); P = {p: P[p] for p in list(P)[first::every]}; no = [P[p] for p in P if not comp(p)]; print("notword: names that nano refuses:", no); return judge(f, list(P), list(P.values())) or len(no) > 0
    P = globals()[f](every, first) if f in RAND else globals()[f](); L = [p for p in P if p not in SAME][0 if f in RAND else first::1 if f in RAND else every]; return judge(f, L, [P[p] for p in L])
SAME = set(BASE["small"] + BASE["wide"]); PARTS = "words known wordsym root notword symbols own near trivia spaces numbers clash cut ops deep arms types auto big chars splice".split(); RAND = ("chars", "splice")
if __name__ == "__main__":
    a = sys.argv[1] if sys.argv[1:] else "gate"; assert a in ("gate", "full") or a in PARTS + ["newbytes", "built", "names", "pipes", "stray", "every"], __doc__; seed = int(os.environ.get("SEED", 1))
    if a == "gate": bad = [f for f, e in (("words", 1), ("known", 1), ("wordsym", 1), ("root", 7), ("notword", 5), ("symbols", 199), ("own", 499), ("near", 5), ("trivia", 211), ("spaces", 29), ("numbers", 23), ("clash", 41), ("cut", 7), ("ops", 29), ("deep", 5), ("arms", 23), ("types", 31), ("auto", 5), ("big", 37)) if part(f, e, seed % e)] + [f for f in RAND if part(f, 3000, seed)]
    elif a == "full": bad = [f for f in PARTS if f not in RAND and part(f)] + [f for f in RAND if part(f, 100000, seed)]
    else: bad = [a] if part(a, *map(int, sys.argv[2:4])) else []
    print("lexgen: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(1 if bad else 0)
