#!/usr/bin/env python3
"""op_probe.py DIR : the operator forms of Nano/Lexer/OpSpec.lean (prefix `-a`, `~~~a`) in every context, nano vs REAL Lean
(Testing/notes/FE_UNARY.md).  MUST: accepted, with Lean's `#eval`.  OTHER: rejected, or accepted with Lean's `#eval`; the ones
Lean accepts are counted as narrow.  LAYOUT: the same for whole texts with an operator at a line start.  The two-operand bodies run on
all pairs of 0, 1, 7, 2^64-2, 2^64-1.  Literal-only operands in all contexts: lit_probe.py.  DIR as feat_fuzz.py's.  Exit 1 on any
finding.  UNPROVEN test glue."""
import sys
W = ("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n"
     "def z (k : UInt64) : UInt64 := if k < 128 then k else 18446744073709551615 - (255 - k)\n"
     "def m (x : List UInt8) : List UInt8 := w (g (z (rd x 0)) (z (rd x 1)))\n")
H = "def f (x y : UInt64) : UInt64 := x * 3 + y\n"
C = "then 111 else 222"
MUST = ["-a", "~~~a", "-a + b", "a - -b", "a * -b", "-a * b", "-a / 3", "-a % 7", "-a <<< 3", "-a >>> (b &&& 63)", "-a >>> b", "~~~a <<< 3", "~~~a >>> b", "a <<< ~~~b", "a >>> (-b)",
  "- -a", "-~~~a", "~~~ ~~~a", "~~~~~~a", "- - ~~~a", "-(a + b)", "~~~(a ||| b) &&& a", "~~~f a b", "-f a b <<< 2", "f (-a) (~~~b)", "f (-f a b) b", "-a - b", "~~~a - b", "~~~a ^^^ -b",
  "-a &&& b ||| ~~~a", "a ^^^ ~~~b", "a^^^-b", "a*-1", "a -b", "a-b", "a- b", "-1 * a", "-5 + a", "a + -5", "~~~0 ^^^ a", "a &&& ~~~0", "-(3 - 5) + a", "a + -(3 - 5)", "~~~(3 - 5) + a",
  "-0", "~~~0", "-5", "-(3 - 5)", "~~~7 + 1", "f (-5) (~~~0)", "f (3 - -5) b", f"if -a < b {C}", f"if a == ~~~b {C}", f"if a > -b && ~~~a != b {C}", f"if !(-a <= b) {C}", f"if ! ~~~a < b {C}",
  f"if -a >= ~~~b || a < -5 {C}", f"if -5 < a {C}", f"if a == -1 {C}", f"if a != ~~~0 {C}", "if a < b then -a else ~~~b", "-(if a < b then a else b)", "~~~(if a < b then 5 else b)",
  "match -a with | 0 => 5 | 1 | 2 => b | x => x", "match ~~~a, -b with | 0, 0 => 5 | 1, _ => 6 | _, 1 => 7 | _, _ => a", "match a with | 0 => -b | 1 => ~~~0 | _ => -5", "f a <| -b", "f a $ ~~~b", "-a |> f b",
  "~~~a |> f b", "f (-a) <| f b <| ~~~a", "let c := -a; c * c", "let c := ~~~a\n  c", "have c := -a; ~~~c", "let (c, d) := (-a, ~~~b); c - d", "let c := -5; c + a", "let c := ~~~0; f c a",
  "(-a)", "((~~~a))", "-(-(-a))", "-a\n    - b", "- a", "~~~ a", "-(a) * b", "-\n    a", "a >>> (-(2 - 5))", "bget (bpush bnew (-a)) 0"]
OTHER = ["~~~rd (put [] (-a)) 0", "a <<< -b", "~~~-a", "f -a b", "f a -b", "f ~~~a b", "f a ~~~b", "-", "a ~~~", "a ~~~b", "~~~", "a -", "-if a < b then a else b", "~~~if a < b then a else b", "-let x := a; x", "- match a with | x => x",
  "let -x := a; a", "match a with | -1 => b | _ => a", "match a with | ~~~0 => b | _ => a", "match a with | (-1) => b | _ => a", "match a, b with | -1, 0 => b | _, _ => a", "a--b", "-- a", "~~a", "~a", "~~ ~a",
  "-f <| a", "-f a <| b", "a |> -f b", f"if ~~~a {C}", f"if -a {C}", "-a < b", "let c := -5; if c < 3 then a else b", f"if -5 < 3 {C}", f"if -5 == ~~~3 {C}", "let c := -5; b", "~~~[]", "-[]", "-bnew", "bsize (-a)",
  "a ~~~ b", "a - ~~~ - b", "a !-b", "-a b", "-(a) b", "~~~(a) (b)", "-()", "(-)", "(~~~)", "(-, a)", "~~~a + (b >>> 3)", "-a ^^^ (b <<< 2)", "let c := a\n  -b", "let c := a\n  ~~~b", "let c := a\n  -b\n  c",
  "let c := -a\n  -c", "match -5 with | 3 => a | _ => b", "match -5, b with | 3, _ => a | _, _ => b", "match ~~~0 with | x => a", "match -(3 - 5) with | 2 => a | _ => b", "(-5 : UInt64) + a", "(-a : UInt64)",
  "-a -> b", "a ==> -b", "a &&-b", "a || ~~~b", "-a : UInt64", "-UInt64", "a - -", "- - -", "-a.b", "-5.3", "-0x10 + a", "~~~0xff &&& a", "a -5", "f a -5", "a (-5)", "-_", "let _ := -a; ~~~_", "f (-a", "-a)"]
MA = "def g (a b : UInt64) : UInt64 :=\n  match a with\n  | 0 => b\n  | _ =>\n"
FU = "def lp : Nat → UInt64 → UInt64\n  | 0, x =>\nIND@\n  | n + 1, x => lp n (-x + 1)\ndef g (a b : UInt64) : UInt64 := lp 3 (a - b)\n"
LAYOUT = [MA + " " * k + e + "\n" for k in range(5) for e in ["-a", "~~~a", "- a", "(-a)", "a", "~~~a - b"]] + [FU.replace("IND", " " * k).replace("@", e) for k in range(4) for e in ["-x", "~~~x", "x"]] + [
  MA.replace("  | _", "| _") + "   -a\n", "def g (a b : UInt64) : UInt64 :=\n-a\n", "def g (a b : UInt64) : UInt64 :=\n~~~\na\n", "def g (a b : UInt64) : UInt64 := -\nf a b\n", "def g (a b : UInt64) : UInt64 := -f\na b\n",
  "def g (a b : UInt64) : UInt64 :=\n  let c :=\n  -a\n  c\n", "def g (a b : UInt64) : UInt64 :=\n  let c :=\n-a;\n  c\n", "def g (a b : UInt64) : UInt64 :=\n  let c := ~~~\n  a\n  c\n",
  "def g (a b : UInt64) : UInt64 :=\n  if a < b then\n-a\n  else\n~~~b\n", "section\ndef g (a b : UInt64) : UInt64 := -a\nend\n", "namespace N1\ndef g (a b : UInt64) : UInt64 := ~~~a\nend N1\ndef g := N1.g\n"]
G = lambda b: H + "def g (a b : UInt64) : UInt64 := " + b + "\n" + W
P = [(b, G(b), True) for b in MUST] + [(b, G(b), False) for b in OTHER] + [(t, H + t + W, False) for t in LAYOUT]

if __name__ == "__main__":
    sys.argv = ["feat_fuzz", sys.argv[1], "1", "0"]
    import feat_fuzz as F
    from multiprocessing import Pool
    V = [0, 1, 7, 254, 255]; INS = [[a, b] for a in V for b in V]   # `z`: 254, 255 are 2^64-2, 2^64-1
    with Pool(F.JOBS) as pool:
        nres = pool.map(F.nano, [(f"o{i}", t, INS) for i, (_, t, _) in enumerate(P)], 4)
        items = [(f"o{i}", t, "m", INS, any(v is not None for v in n.values())) for i, ((_, t, _), n) in enumerate(zip(P, nres))]
        lres = {}
        # one text per file where a syntax error could swallow the next namespace
        k = len(MUST)
        for d in pool.imap_unordered(F.lean_batch, [("o0", items[:k])] + [(f"o{j}", items[j:j + 1]) for j in range(k, len(items))]): lres.update(d)
    acc = both = fails = 0; narrow = []
    for i, ((name, t, must), n) in enumerate(zip(P, nres)):
        l = lres[f"o{i}"]; x = F.verdict(n, l)
        if x is None: acc += 1
        elif x != "skip": fails += 1; print(f"{x[0]}: {name}: {x[1]}")
        elif l is None: both += 1
        else: narrow.append(name)
        if must and x == "skip": fails += 1; print(f"REJECTED (a supported form{', by Lean too' if l is None else ''}): {name}")
    print("narrow (Lean accepts, nano rejects): " + "; ".join(repr(s) for s in narrow))
    print(f"op_probe: {len(P)} texts on {' '.join(t[0] for t in F.TARGETS)}: {acc} accepted with Lean's output, {len(narrow)} narrow, {both} rejected by both, {fails} FAIL")
    sys.exit(1 if fails or acc < len(MUST) else 0)
