#!/usr/bin/env python3
"""cmp_probe.py DIR : the conditions of FEAT-COMPARE (Testing/notes/FEAT_COMPARE.md) vs REAL Lean.  Each probe is
elaborated by Lean (Prelude inlined, plain `lean`, `#eval m` on a fixed input) and compiled by B2 (RISC-V) and GA_arm
(native A64) under qemu, and by N_x86 when DIR has N_x86.bin and shim_x86 (as widen_probe.py).  FAIL (exit 1): nano
accepts a text Lean rejects (GAP), or nano's output differs from Lean's `#eval` (MEANING).  Lean-valid texts nano rejects
are listed as narrow (allowed).  The two-operand probes run the condition on all 25 pairs of the values
0, 1, 2^64-1, 7, 2^64-2; the four-operand probes on all 81 choices of 0, 1, 2^64-1.  UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INP = bytes([0, 1, 255, 7, 9])
V5 = ("def val ( x : List UInt8 ) ( k : UInt64 ) : UInt64 := if k == 0 then rd x 0 else if k == 1 then rd x 1\n"
      "  else if k == 2 then rd x 0 - 1 else if k == 3 then rd x 3 else rd x 0 - 2\n\n")
def two(cond):  # f a b on the 25 pairs
    return (V5 + f"def f ( a b : UInt64 ) : UInt64 := if {cond} then 1 else 0\n\n"
            "def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0 , x , k , o => o\n"
            "  | n + 1 , x , k , o => g n x ( k + 1 ) ( put o ( f ( val x ( k / 5 ) ) ( val x ( k % 5 ) ) ) )\n\n"
            "def m ( x : List UInt8 ) : List UInt8 := g 25 x 0 [ ]\n")
def four(cond):  # f a b c d on the 81 choices
    return (V5 + f"def f ( a b c d : UInt64 ) : UInt64 := if {cond} then 1 else 0\n\n"
            "def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0 , x , k , o => o\n"
            "  | n + 1 , x , k , o => g n x ( k + 1 ) ( put o ( f ( val x ( k / 27 % 3 ) ) ( val x ( k / 9 % 3 ) ) "
            "( val x ( k / 3 % 3 ) ) ( val x ( k % 3 ) ) ) )\n\n"
            "def m ( x : List UInt8 ) : List UInt8 := g 81 x 0 [ ]\n")
HD = "def h ( a : UInt64 ) : UInt64 := a * 3 + 1\n\n"
M = lambda body: f"def m ( x : List UInt8 ) : List UInt8 := {body}\n"
P = [
 # each comparison
 ("a > b", two("a > b")), ("a >= b", two("a >= b")), ("a <= b", two("a <= b")), ("a != b", two("a != b")),
 ("a < b (plain)", two("a < b")), ("a == b (plain)", two("a == b")),
 # not, parentheses
 ("!(a < b)", two("! ( a < b )")), ("!(a == b)", two("! ( a == b )")), ("!(a > b)", two("! ( a > b )")),
 ("! a < b (Lean: ! takes the comparison)", two("! a < b")), ("!(a >= b)", two("! ( a >= b )")),
 ("!(!(a <= b))", two("! ( ! ( a <= b ) )")), ("(a < b)", two("( a < b )")), ("((a > b)) (narrow: a doubled group)", two("( ( a > b ) )")),
 ("(a != b) twice negated", two("! ( ! ( a != b ) )")),
 # and, or
 ("a > b && b != 0", two("a > b && b != 0")), ("a >= b || b == 7", two("a >= b || b == 7")),
 ("a > b && c != d", four("a > b && c != d")), ("a > b || c != d", four("a > b || c != d")),
 ("a > b && c != d || !(a <= d)", four("a > b && c != d || ! ( a <= d )")),
 ("(a < b || c < d) && a != c", four("( a < b || c < d ) && a != c")),
 ("!(a < b && c < d)", four("! ( a < b && c < d )")),
 ("a == b || c == d || a == d", four("a == b || c == d || a == d")),
 ("a < b && b < c && c < d", four("a < b && b < c && c < d")),
 ("a < b || c < d && a == d (&& first)", four("a < b || c < d && a == d")),
 ("!(a > b) && !(c > d)", four("! ( a > b ) && ! ( c > d )")),
 ("((a <= b) || (c >= d)) && (a != d)", four("( ( a <= b ) || ( c >= d ) ) && ( a != d )")),
 ("a >= b && (c <= d || a > c) && b != d", four("a >= b && ( c <= d || a > c ) && b != d")),
 ("! a == b || c > d", four("! a == b || c > d")),
 # operands
 ("a + 1 > b", two("a + 1 > b")), ("a > b + 1", two("a > b + 1")), ("a * 2 >= b - 1", two("a * 2 >= b - 1")),
 ("a >>> 1 > b", two("a >>> 1 > b")), ("a > b >>> 1 (narrow: literal left of a shift operand)", two("a > b >>> 1")),
 ("(a + b) > (if a == b then 1 else 2)", two("( a + b ) > ( if a == b then 1 else 2 )")),
 ("(if a > b then a else b) >= 7", two("( if a > b then a else b ) >= 7")),
 ("a > 3", two("a > 3")), ("3 > a", two("3 > a")), ("a != 0", two("a != 0")), ("0 < a && a <= 7", two("0 < a && a <= 7")),
 ("a > 18446744073709551614", two("a > 18446744073709551614")),
 ("3 > 2 (narrow: two literals)", two("3 > 2")),
 # in else-if chains and nested conditions
 ("else-if chain", V5 + "def f ( a b : UInt64 ) : UInt64 := if a > b then 1 else if a >= b then 2 else if a != b && a <= b then 3 else 4\n\n"
   "def m ( x : List UInt8 ) : List UInt8 := put ( put ( put [ ] ( f ( val x 2 ) ( val x 1 ) ) ) ( f ( val x 1 ) ( val x 1 ) ) ) ( f ( val x 0 ) ( val x 2 ) )\n"),
 ("condition inside a condition's operand", two("( if a != b || a == 0 then a else b ) > ( if a <= b then b else a )")),
 # Lean rejects these: nano must too
 ("reject: a > b > c", four("a > b > c")), ("reject: a && b", two("a && b")), ("reject: ! a", two("! a")),
 ("reject: a || b < c", four("a || b < c")),
 ("let with a comparison (narrow: comparisons only in if conditions)", M("let c := rd x 0 > rd x 1 ; put [ ] ( if c then 1 else 0 )")),
 ("reject: >= outside an if", M("put [ ] ( rd x 0 >= rd x 1 )")),
 ("reject: ( ) empty condition", two("( )")),
 ("reject: a < b &&", two("a < b &&")),
 ("reject: a ! b", two("a ! b")),
 # `!` may end a Lean name: `a!=c` is the name `a!` then `=c` (Lean rejects); nano rejects a word followed by `!`
 ("reject: a!=b (a! is a name)", two("a!=b")), ("reject: a!= b", two("a!= b")),
 ("reject: h a!=b", V5 + "def h ( a : UInt64 ) : UInt64 := a + 1\n\n" + two("h a!=b").replace(V5, "")),
 ("reject: let v1 := a; v1!=b", V5 + "def f ( a b : UInt64 ) : UInt64 := let v1 := a ; if v1!=b then 1 else 0\n\n" + two("a < b").split("def f ( a b : UInt64 ) : UInt64 := if a < b then 1 else 0\n\n")[1]),
 ("reject: then! (keyword then !)", two("a < b then! ( a < b ) then 1 else 0 else if a < b")),
 ("reject: a?=b", two("a?=b")),
 ("a !=b", two("a !=b")), ("5!=b", two("5!=b")), ("(a)!=b", two("( a )!=b")), ("a != b+1 tight", two("a != b+1")),
 # the pipeline pass runs before this stage (DsSpec stage order): `|>` `<|` bind looser than every comparison, `!` binds
 # tighter than `<|`; a pipe inside parentheses is an operand
] + [(n, two(c).replace(V5, V5 + HD)) for n, c in [
 ("pipe: ( a |> h ) > b", "( a |> h ) > b"), ("pipe: a |> h > b (Lean: |> takes h > b)", "a |> h > b"),
 ("pipe: a > b |> h (Lean: h gets the comparison)", "a > b |> h"),
 ("pipe: h <| a >= b && b != 0 (Lean: h gets the condition)", "h <| a >= b && b != 0"),
 ("pipe: ( h <| a ) >= b && b != 0", "( h <| a ) >= b && b != 0"), ("pipe: ! h <| a (Lean: ! h)", "! h <| a"),
 ("pipe: ! ( ( h <| a ) > b )", "! ( ( h <| a ) > b )"), ("pipe: a |> h != b (Lean: |> takes h != b)", "a |> h != b"),
 ("pipe: ( a |> h ) != b", "( a |> h ) != b"), ("pipe: h a > h <| b (Lean: <| takes h a > h)", "h a > h <| b"),
 ("pipe: h a > ( h <| b ) || ( b |> h ) == a", "h a > ( h <| b ) || ( b |> h ) == a")]] + [
 # a match scrutinee with a pipe, its arms with conditions (or-pattern: fematch)
 ("pipe: match a |> h with | 1 | 4 => if b > 0 ... | _ => if ( h <| b ) >= a ...",
  (V5 + HD + "def f ( a b : UInt64 ) : UInt64 := match a |> h with\n  | 1 | 4 => if b > 0 then 1 else 0\n"
   "  | _ => if ( h <| b ) >= a then 1 else 0\n\n") + two("a < b").split("then 1 else 0\n\n", 1)[1]),
 ("pipe: match h <| a > b with (Lean: h gets the comparison)",
  (V5 + HD + "def f ( a b : UInt64 ) : UInt64 := match h <| a > b with\n  | 1 => 1\n  | _ => 0\n\n")
   + two("a < b").split("then 1 else 0\n\n", 1)[1]),
]
# the compilers: B2 (RISC-V) and GA_arm (A64) under qemu; N_x86 (C with the x86-64 back end, native) when DIR has it
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
fails = narrow = 0
open(f"{T}/inp", "wb").write(INP)
for i, (name, src) in enumerate(P):
    lsrc = pre + f"\nnamespace P{i}\n{src}\n#eval (m {list(INP)}).map (·.toNat)\nend P{i}\n"
    open(f"{T}/p{i}.lean", "w", newline="").write(lsrc)
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True)
    lout = out.stdout + out.stderr
    L = "REJ" if "error" in lout else "ok"
    lv = re.findall(r"\[[0-9,\s]*\]", out.stdout)  # Lean wraps long lists over lines
    lv = re.sub(r"\s", "", lv[-1]) if (L == "ok" and lv) else None
    open(f"{T}/s{i}.src", "wb").write(src.encode())
    n = {}
    for tag, q, b, c in TARGETS:
        code = RC.compiled(q + [f"{D}/{b}", f"{D}/{c}"], src.encode())
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        r = RC.output(q + [f"{D}/{b}", f"{T}/c{i}.{tag}"], INP)
        n[tag] = "[" + ",".join(str(v) for v in r) + "]"
    assert len({n[t[0]] is None for t in TARGETS}) == 1, f"the compilers disagree on {name}: {n}"
    N = "REJ" if n["rv"] is None else "ok"
    flag = ""
    if L == "REJ" and N == "ok": flag = "  <== GAP"; fails += 1
    elif L == "ok" and N == "REJ" and "(narrow" in name: flag = "  (narrow)"; narrow += 1   # known, by name; any other refusal FAILS
    elif L == "ok" and N == "REJ": flag = "  <== REJECTED (a supported form)"; fails += 1
    elif L == "ok" and N == "ok" and not all(n[t[0]] == lv for t in TARGETS): flag = f"  <== MEANING lean={lv} nano={n}"; fails += 1
    print(f"lean={L:3} nano={N:3} :: {name}{flag}")
print(f"cmp_probe: {len(P)} probes on {' '.join(t[0] for t in TARGETS)}, {fails} FAIL, {narrow} narrow")
sys.exit(1 if fails else 0)
