#!/usr/bin/env python3
"""pairs.py [OUT.tsv [FEATURE]] : every feature of nano with every other one in one program, in 8 ways, and a TABLE: how many of the pair's programs Lean takes and how many nano.  A pair with 0 of nano's is a hole of the kind "a built list and `Bool` in one program are refused", which no other set shows.
Ways: one def after the other; each calling the other from its middle; each written into the middle of the other; both in one structure's fields and arms; the pair in a namespace or section; the later one's declarations right in front of the earlier one's (a structure behind a def).
Prints the pairs where nano takes none, and the features that nano does not take alone.  FEATURE: only pairs with it.  As lexgen.py: 0 wrong values, 0 wrong accepts.  After prep.sh.  A new form of nano: one line in FEATS, then this."""
import collections, itertools, os, random, re, sys
from multiprocessing import Pool
from judge import W, alone, batch, nano
# name, declarations (§: a letter of its own), body of a def (a b : UInt64) (i : List UInt8) : UInt64; {} is a UInt64 value inside, which may use a, b, i
FEATS = [("plain", "", "{} * 3 + a"),
 ("enum", "inductive C§ where\n  | r§ | s§ | t§\ndef c§ (x : UInt64) : C§ := if x < 3 then .r§ else if x < 9 then C§.s§ else .t§\n", "match c§ a with | .r§ => {} | .s§ => b | .t§ => 7"),
 ("enum ==", "inductive C§ where\n  | r§ | s§\nderiving DecidableEq\ndef c§ (x : UInt64) : C§ := if x < 3 then .r§ else .s§\n", "if c§ a == .r§ then {} else b + 1"),
 ("enum fields", "inductive C§ where\n  | r§ | s§ (x y : UInt64) | t§ (z : UInt64)\ndef c§ (x : UInt64) : C§ := if x < 3 then .s§ x 5 else if x < 9 then .t§ 4 else .r§\n", "match c§ a with | .r§ => b | .s§ x y => x + y * {} | .t§ z => z"),
 ("arm of several", "inductive C§ where\n  | r§ | s§ | t§\ndef c§ (x : UInt64) : C§ := if x < 3 then .r§ else if x < 9 then .s§ else .t§\n", "match c§ a with | .r§ | .s§ => {} | .t§ => b"),
 ("structure", "structure S§ where\n  x : UInt64\n  y : UInt64\n", "let p : S§ := ⟨{}, b⟩; p.x - p.y"),
 ("update", "structure S§ where\n  x : UInt64\n  y : UInt64\ndef u§ (p : S§) (v : UInt64) : S§ := { p with y := v }\n", "let p : S§ := { x := a, y := b }; let q : S§ := u§ p ({}); q.x * 2 + q.y"),
 ("structure in structure", "structure S§ where\n  x : UInt64\n  y : UInt64\nstructure T§ where\n  s : S§\n  k : UInt64\n", "let p : T§ := ⟨⟨a, b⟩, {}⟩; p.s.x + p.k"),
 ("structure with list", "structure S§ where\n  n : UInt64\n  l : Bytes\n", "let p : S§ := ⟨{}, put (put [] a) b⟩; p.n + rd p.l 1"),
 ("field name", "structure S§ where\n  x : UInt64\n  y : UInt64\ndef h§ (p : S§) : UInt64 := p.x + 2 * p.y\n", "h§ ⟨a, {}⟩"),
 ("Option", "def o§ (x : UInt64) : Option UInt64 := if x < 5 then some (x + 1) else none\n", "match o§ a with | none => b | some v => v + {}"),
 ("Bool def", "def e§ (x y : UInt64) : Bool := x == y\n", "if e§ a b then {} else 4"),
 ("Bool ops", "", "if a < 3 && !(b == 1) || a == 200 then {} else b"),
 ("Bool let", "", "let c := a < b; if c then {} else 5"),
 ("true false", "def e§ (x : UInt64) : Bool := if x == 1 then true else false\n", "if e§ b then {} else 8"),
 ("and or not", "", "if a < 3 ∧ ¬ b = 1 ∨ a = 200 then {} else b"),
 ("pair", "def p§ (x y : UInt64) : UInt64 × UInt64 := (y, x + 1)\n", "let (c, d) := p§ a ({}); c * 2 - d"),
 ("loop", "def l§ : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => l§ n (x * 3 + 1)\n", "l§ 3 ({})"),
 ("loop, match", "def l§ (n : Nat) (x : UInt64) : UInt64 := match n with | 0 => x | k + 1 => l§ k (x + 5)\n", "l§ 2 ({})"),
 ("loop over input", "def l§ : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, _, _, r => r\n  | n + 1, x, j, r => l§ n x (j + 1) (r + rd x j)\n", "l§ (len' i) i 0 ({})"),
 ("match numbers", "", "match a with | 0 => b | 1 | 200 => {} | n => n + 2"),
 ("equations", "def q§ : UInt64 → UInt64 → UInt64\n  | 0, y => y\n  | x, 7 => x\n  | x, y => x - y\n", "q§ a ({})"),
 ("pipes", "def h§ (x : UInt64) : UInt64 := x * 5 + 1\n", "h§ <| {} + b |> h§"),
 ("if", "", "if a < 3 then {} else if b < 3 then 5 else a"),
 ("lets", "", "let c := {}; let d := c + a; d * c"),
 ("let type", "", "let c : UInt64 := {}; c + 2"),
 ("bits", "", "({} >>> 1) ||| (a <<< 3) &&& ~~~b"), ("number type", "", "(8 : UInt64) + {}"), ("hex", "", "0xff - {}"), ("percent", "", "let n := {}; n%7 + a%3"), ("max", "", "max a {}"),
 ("read input", "", "rd i 1 + len i * {}"), ("Buf", "", "let l := bpush (bpush bnew a) {}; let l := bset l 0 9; bget l 0 + bget l 1 + bsize l"), ("Bytes", "", "let l := put (put [] a) {}; rd l 1 + len l"),
 ("Bytes def", "def w§ (o : Bytes) (x : UInt64) : Bytes := put (put o x) 3\n", "let l := w§ [] ({}); rd l 0 + len l"),
 ("if []", "", "let l := if a < 3 then put [] {} else []; rd l 0 + len l"),
 ("list of a loop", "def l§ : Nat → Buf → UInt64 → Buf\n  | 0, o, _ => o\n  | n + 1, o, x => l§ n (bpush o x) (x + 1)\n", "let l := l§ 5 bnew ({}); bget l 4 + bsize l"),
 ("read [] ::", "def v§ : List UInt8 → UInt64\n  | [] => 1\n  | b :: t => b.toUInt64 + v§ t * 2\n", "v§ i + {}"),
 ("read match", "def v§ (x : List UInt8) (r : UInt64) : UInt64 := match x with\n  | [] => r\n  | b :: t => v§ t (r * 3 + b.toUInt64)\n", "v§ i ({})"),
 ("text", "", "let l := puts [] \"ab\"; rd l 1 + {}"), ("text of a def", "def s§ (x : UInt64) : String := if x < 3 then \"low\" else \"high\"\n", "len (puts [] (s§ a)) + {}"), ("text field", "structure S§ where\n  n : UInt64\n  s : String\n", "let p : S§ := ⟨{}, \"xyz\"⟩; p.n + len (puts [] p.s)"),
 ("character", "", "if a == 'a'.val.toUInt64 then b else {} + '\\n'.val.toUInt64"),
 ("private, inline", "@[inline] private def z§ (x : UInt64) : UInt64 := x + 9\n", "z§ ({})"), ("comments", "/-- doc -/\ndef z§ (x : UInt64) : UInt64 := /- c -/ x + 9 -- end\n", "z§ ({}) /- in -/ + 1"),
 ("own section", "section\ndef z§ (x : UInt64) : UInt64 := x + 9\nend\n", "z§ ({})"), ("constant", "def k§ : UInt64 := 77\n", "k§ + {}"), ("lines", "", "\n    let c := {}\n    let d :=\n      c + b\n    if c < d then\n      d\n    else\n      c"),
 ("build ::", "def v§ : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => b :: v§ t\n", "let l := v§ i; rd l 0 + {}"), ("build ++", "def v§ : List UInt8 → List UInt8\n  | [] => [7]\n  | b :: t => v§ t ++ [b]\n", "let l := v§ i; rd l 0 + {}"), ("build number", "def v§ (x : UInt64) : List UInt8 := x.toUInt8 :: (x >>> 8).toUInt8 :: [1]\n", "let l := v§ ({}); rd l 0 + len l"),
 ("build let", "def v§ (i : List UInt8) (x : UInt64) : List UInt8 := let y := i ++ [x.toUInt8]; y ++ [3]\n", "let l := v§ i ({}); rd l 0 + len l"), ("build if", "def v§ (x : UInt64) : List UInt8 := if x < 40 then [] else (if x < 90 then [1] else [2, 3]) ++ [x.toUInt8]\n", "let l := v§ ({}); rd l 0 + len l"),
 ("build copy", "def v§ : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => if b.toUInt64 < 9 then t else b :: v§ t\n", "let l := v§ i; rd l 0 + len l + {}"), ("build out", "def v§ (x : UInt64) : List UInt8 → List UInt8\n  | [] => [x.toUInt8]\n  | b :: t => (b.toUInt64 + x).toUInt8 :: v§ (x + 1) t\n", "let l := v§ ({}) i; rd l 0 + len l")]
M = "def m (i : List UInt8) : List UInt8 :=\n  let r := g (rd i 0) (rd i 1) i; put (put [] r) (r >>> 8)\n"; HD = " (a b : UInt64) (i : List UInt8) : UInt64 := "
def make(f, g):
    """the pair's programs"""
    (_, df, bf), (_, dg, bg) = f, g; a, b = [x.replace("§", "A") for x in (df, bf)], [x.replace("§", "B") for x in (dg, bg)]; S = "(a + b)"; P = []
    fA, gB = f"def fA{HD}" + a[1].replace("{}", S) + "\n", f"def fB{HD}" + b[1].replace("{}", S) + "\n"
    def par(x): return "(" + x + ")" if "\n" not in x else S
    P.append(a[0] + fA + b[0] + gB + f"def g{HD}fA a b i * 3 + fB b a i\n" + M)
    P.append(b[0] + gB + a[0] + f"def g{HD}" + a[1].replace("{}", "(fB a b i)") + "\n" + M); P.append(a[0] + fA + b[0] + f"def g{HD}" + b[1].replace("{}", "(fA a b i)") + "\n" + M)
    P.append(a[0] + b[0] + f"def g{HD}" + a[1].replace("{}", par(b[1].replace("{}", S))) + "\n" + M); P.append(a[0] + b[0] + f"def g{HD}" + b[1].replace("{}", par(a[1].replace("{}", S))) + "\n" + M)
    P.append("namespace Nn7\n" + P[0] + "end Nn7\n"); P.append("section\n" + b[0] + a[0] + gB + fA + "end\n" + f"def g{HD}if fA a b i < fB a b i then fB b b i else fA a a i\n" + M)
    P.append(b[0] + a[0] + gB + fA + f"def g{HD}fA a b i ^^^ fB b a i\n" + M); return P
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); only = sys.argv[2:3]; L = []
    for f, g in itertools.combinations_with_replacement(FEATS, 2):
        if not only or only[0] in (f[0], g[0]): L += [((f[0], g[0]), t) for t in make(f, g)]
    T = [t for _, t in L]
    with Pool(int(os.environ.get("J", 4))) as p: N = p.map(nano, T, chunksize=20); R = [x for l in p.imap(batch, [(f"p{k}", T[k:k + 100]) for k in range(0, len(T), 100)]) for x in l]
    Z = collections.defaultdict(lambda: [0, 0, 0]); no = []
    for (k, t), n, r in zip(L, N, R):
        z = Z[k]; z[0] += 1; z[1] += r not in (None, "slow"); z[2] += n is not None
        if n is None and r not in (None, "slow"): no.append((k, t))
    X = [i for i, (n, r) in enumerate(zip(N, R)) if n is not None and r != "slow" and n != r]; X = [i for i, v in zip(X, map(alone, [T[i] for i in X])) if v[0] != N[i] and v[0] != "slow"]; bad = len(X); print(f"pairs: {len(T)} programs, Lean takes {sum(r not in (None, 'slow') for r in R)}, nano accepts {sum(n is not None for n in N)}, wrong {bad}, no answer from Lean {sum(r == 'slow' for r in R)}", flush=True)
    for i in X[:10]: print("  WRONG", L[i][0], repr(T[i]), "nano", N[i][:3], "Lean", R[i] and R[i][:3])
    al = [f[0] for f in FEATS if not Z.get((f[0], f[0]), [1, 1, 1])[2]]
    print("nano takes none of these alone:", al); H = [k for k, z in Z.items() if z[1] and not z[2] and not set(k) & set(al)]; print(len(Z), "pairs;", len(H), "with no accepted program though both features are taken alone:"); [print("  0", k, Z[k]) for k in H]
    ways = collections.Counter(); [ways.update([j % 8]) for j, (n, r) in enumerate(zip(N, R)) if n is None and r not in (None, "slow")]; print("refused though right, by way:", dict(sorted(ways.items())))
    if sys.argv[1:2]:
        F = [f[0] for f in FEATS]
        with open(sys.argv[1], "w") as o:
            print("nano/Lean", *F, sep="\t", file=o)
            for f in F: print(f, *[f"{z[2]}/{z[1]}" if (z := Z.get((f, g)) or Z.get((g, f))) else "" for g in F], sep="\t", file=o)
    sys.exit(bad > 0)
