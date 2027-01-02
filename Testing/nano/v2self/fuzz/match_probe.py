#!/usr/bin/env python3
"""match_probe.py DIR [SEED [N]] : the `match` forms of FE_MATCH (Testing/notes/FE_MATCH.md) vs REAL Lean: or-patterns of
literals, two scrutinees, and the forms that already worked.  Fixed probes, then N random matches (arms drawn from a
small literal set, so that redundant and non-exhaustive matches are frequent).  Every text is elaborated by Lean
(Prelude inlined, one namespace per text, `#eval m` on fixed inputs) and compiled by B2 (RISC-V) and GA_arm (native
A64) under qemu, and by N_x86 (native x86-64; main_checks X86=1) when DIR has N_x86.bin and shim_x86.
FAIL (exit 1): nano accepts a text Lean rejects (GAP), nano's output differs from Lean's `#eval` (MEANING), or a probe
marked `must` (Lean-valid, in the supported forms) is rejected by nano.  Lean-valid texts nano rejects are otherwise
listed as narrow (allowed).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm (and N_x86.bin shim_x86).  UNPROVEN test glue."""
import os, random, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D = sys.argv[1]
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261226
N = int(sys.argv[3]) if len(sys.argv) > 3 else 150
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INPS = [bytes(v) for v in ([7, 200, 3, 0, 255], [0, 0, 1, 1, 0], [1, 0, 0, 2, 9], [0, 1, 5, 0, 0], [1, 1, 1, 1, 1],
                           [2, 3, 0, 0, 0], [0, 2, 9, 2, 0], [2, 2, 2, 1, 2], [3, 1, 4, 1, 3])]
W = "def m ( x : List UInt8 ) : List UInt8 := put ( put [ ] ( g ( rd x 0 ) ( rd x 1 ) ( rd x 2 ) ) ) ( g ( rd x 3 ) ( rd x 4 ) 9 )\n"
G = lambda b: "def g ( a b c : UInt64 ) : UInt64 := " + b + "\n\n" + W
G0 = lambda b: "def g0 ( a b : UInt64 ) : UInt64 := a + b\n\n" + G(b)
# (name, text, must): must = nano has to accept it (a Lean-valid text in a supported form)
P = [
 # forms that worked before FE_MATCH (regression)
 ("two literal arms", G("match a with\n  | 0 => b\n  | 1 => c\n  | _ => a"), True),
 ("many literal arms, hex", G("match a with\n  | 0 => b\n  | 1 => c\n  | 2 => 9\n  | 3 => 1\n  | 0xFF => 2\n  | 200 => 3\n  | _ => a"), True),
 ("variable arm", G("match a with\n  | 0 => b\n  | n => n + c"), True),
 ("match ( a )", G("match ( a ) with\n  | 0 => b\n  | _ => c"), True),
 ("match ( a + 1 )", G("match ( a + 1 ) with\n  | 0 => b\n  | _ => c"), True),
 ("one line", G("match a with | 0 => b | _ => c"), True),
 ("let value in parens", G("let u : UInt64 := ( match a with\n    | 0 => b\n    | _ => c ) ;\n  u + 1"), True),
 ("let value, `;` after the last arm", G("let u : UInt64 := match a with\n    | 0 => b\n    | _ => c ;\n  u + 1"), True),
 ("call argument", G0("g0 ( match a with\n  | 0 => b\n  | _ => c ) b"), True),
 ("then-branch", G("if b == 0 then match a with\n    | 0 => b\n    | _ => c\n  else a"), True),
 ("nested in the last arm", G("match a with\n  | 0 => b\n  | _ => match b with\n    | 0 => c\n    | _ => a"), True),
 ("nested in parens in the first arm", G("match a with\n  | 0 => ( match b with\n    | 0 => c\n    | _ => a )\n  | _ => b"), True),
 ("reject: duplicate literal arm", G("match a with\n  | 0 => b\n  | 0 => c\n  | _ => a"), False),
 ("reject: no catch-all arm", G("match a with\n  | 0 => b\n  | 1 => c"), False),
 # or-patterns of literals
 ("or: 0 | 1", G("match a with\n  | 0 | 1 => b\n  | _ => c"), True),
 ("or: three literals, then a literal arm", G("match a with\n  | 0 | 1 | 7 => b\n  | 2 => 5\n  | _ => c"), True),
 ("or: later arm", G("match a with\n  | 3 => 1\n  | 0 | 2 => b\n  | 1 | 7 | 200 => c\n  | _ => a"), True),
 ("or: hex, separators, binary", G("match a with\n  | 0x0 | 0b1 => b\n  | 2_00 | 0o7 => c\n  | _ => a"), True),
 ("or: one line", G("match a with | 0 | 1 => b | 2 | 3 => c | _ => a"), True),
 ("or: no spaces", G("match a with\n  | 0|1 => b\n  | _ => c"), True),
 ("or: next literal on a new line, same column", G("match a with\n  | 0\n  | 1 => b\n  | _ => c"), True),
 ("or: next literal on a new line, indented", G("match a with\n  | 0\n    | 1 => b\n  | _ => c"), True),
 ("or: variable arm after", G("match a with\n  | 0 | 1 => b\n  | n => n + c"), True),
 ("or: scrutinee an expression", G("match a + b with\n  | 0 | 1 => b\n  | _ => c"), True),
 ("or: scrutinee a literal (a Nat in Lean)", G("match 7 with\n  | 0 | 7 => b\n  | _ => c"), True),
 ("or: in parens as an argument", G0("g0 ( match a with\n  | 0 | 1 => b\n  | _ => c ) b"), True),
 ("or: nested matches", G("match a with\n  | 0 | 1 => ( match b with\n    | 0 | 2 => c\n    | _ => a )\n  | _ => match c with\n    | 9 | 3 => 1\n    | _ => 2"), True),
 ("or: largest literal", G("match a + 18446744073709551615 with\n  | 18446744073709551615 | 0 => b\n  | _ => c"), True),
 ("or reject: the same literal twice in one arm", G("match a with\n  | 0 | 0 => b\n  | _ => c"), False),
 ("or reject: a literal of an earlier or-arm", G("match a with\n  | 0 | 1 => b\n  | 1 => 4\n  | _ => c"), False),
 ("or reject: a literal of an earlier arm in an or-arm", G("match a with\n  | 1 => 4\n  | 0 | 1 => b\n  | _ => c"), False),
 ("or reject: equal values in other bases", G("match a with\n  | 16 | 0x10 => b\n  | _ => c"), False),
 ("or reject: no catch-all arm", G("match a with\n  | 0 => b\n  | 1 | 2 => c"), False),
 ("or reject: an arm after `0 | _`", G("match a with\n  | 0 | _ => b\n  | _ => c"), False),
 ("or narrow: `0 | _` (Lean accepts)", G("match a with\n  | 0 | _ => b"), False),
 ("or narrow: `0 | n` (Lean accepts)", G("match a with\n  | 0 | n => b"), False),
 ("or reject: `| 0 | => b`", G("match a with\n  | 0 | => b\n  | _ => c"), False),
 ("or reject: `| 0 | 1 | => b`", G("match a with\n  | 0 | 1 | => b\n  | _ => c"), False),
 # two scrutinees
 ("two: 0 , 0 / _ , _", G("match a , b with\n  | 0 , 0 => c\n  | _ , _ => a"), True),
 ("two: four arms", G("match a , b with\n  | 0 , 0 => c\n  | 0 , _ => 5\n  | _ , 0 => b + 3\n  | _ , _ => a"), True),
 ("two: 0 , _ / _ , 0 / _ , _", G("match a , b with\n  | 0 , _ => c\n  | _ , 0 => 6\n  | _ , _ => a"), True),
 ("two: truth table", G("match a , b with\n  | 0 , 0 => 1\n  | 0 , 1 => 2\n  | 1 , 0 => 3\n  | 1 , 1 => 4\n  | _ , _ => c"), True),
 ("two: (0,1) (1,0) (0,0)", G("match a , b with\n  | 0 , 1 => 2\n  | 1 , 0 => 3\n  | 0 , 0 => 1\n  | _ , _ => c"), True),
 ("two: pair then its first literal with _", G("match a , b with\n  | 0 , 0 => 2\n  | 0 , _ => 1\n  | _ , _ => c"), True),
 ("two: only the catch-all arm", G("match a , b with\n  | _ , _ => 2"), True),
 ("two: scrutinees are expressions", G("match a + 1 , b * 2 with\n  | 1 , 0 => c\n  | _ , _ => a"), True),
 ("two: scrutinees in parens", G("match ( a + b ) , ( c ) with\n  | 1 , 9 => c\n  | _ , _ => a"), True),
 ("two: a tuple-free call with a comma inside parens", G0("match g0 ( a ) ( b ) , c with\n  | 1 , 9 => c\n  | _ , _ => a"), True),
 ("two: no spaces around commas", G("match a, b with\n  | 0, 1 => 1\n  | _, _ => 2"), True),
 ("two: one line", G("match a , b with | 0 , 1 => 1 | _ , _ => 2"), True),
 ("two: first scrutinee a literal (a Nat in Lean)", G("match 7 , b with\n  | 7 , 0 => c\n  | _ , _ => a"), True),
 ("two: large literals", G("match a + 18446744073709551615 , b with\n  | 18446744073709551615 , 1 => c\n  | 4294967296 , 0 => 2\n  | _ , _ => a"), True),
 ("two: nested in parens in an arm", G("match a , b with\n  | 0 , 1 => ( match c with\n    | 9 => 3\n    | _ => 4 )\n  | _ , _ => 2"), True),
 ("two: nested two-scrutinee match in the last arm", G("match a , b with\n  | 0 , 1 => 5\n  | _ , _ => match b , c with\n    | 0 , 9 => 3\n    | _ , _ => 4"), True),
 ("two: one-scrutinee match inside, or-pattern", G("match a , b with\n  | 0 , _ => ( match c with\n    | 9 | 2 => 3\n    | _ => 4 )\n  | _ , 1 => 7\n  | _ , _ => 2"), True),
 ("two: as a let value", G("let u : UInt64 := ( match a , b with\n    | 0 , 0 => 4\n    | _ , _ => c ) ;\n  u + 1"), True),
 ("two: as an argument", G0("g0 ( match a , b with\n  | 0 , 0 => 4\n  | _ , _ => c ) b"), True),
 ("two reject: 0 , _ then 0 , 0", G("match a , b with\n  | 0 , _ => c\n  | 0 , 0 => 6\n  | _ , _ => a"), False),
 ("two reject: _ , 0 then 1 , 0", G("match a , b with\n  | _ , 0 => 2\n  | 1 , 0 => 1\n  | _ , _ => c"), False),
 ("two reject: the same pair twice", G("match a , b with\n  | 0 , 1 => c\n  | 0 , 1 => 6\n  | _ , _ => a"), False),
 ("two reject: 0 , _ twice", G("match a , b with\n  | 0 , _ => 2\n  | 0 , _ => 1\n  | _ , _ => c"), False),
 ("two reject: _ , 1 twice", G("match a , b with\n  | _ , 1 => 2\n  | _ , 1 => 1\n  | _ , _ => c"), False),
 ("two reject: pair covered by 0 , _ and _ , 1", G("match a , b with\n  | 0 , _ => 2\n  | _ , 1 => 1\n  | 0 , 1 => 7\n  | _ , _ => c"), False),
 ("two reject: an arm after the catch-all", G("match a , b with\n  | _ , _ => c\n  | 0 , 1 => 6"), False),
 ("two reject: no catch-all arm", G("match a , b with\n  | 0 , _ => c\n  | _ , 0 => 6"), False),
 ("two reject: one pattern in an arm", G("match a , b with\n  | 0 => c\n  | _ , _ => 6"), False),
 ("two reject: one pattern in the catch-all", G("match a , b with\n  | 0 , 0 => c\n  | _ => 6"), False),
 ("two reject: two patterns, one scrutinee", G("match a with\n  | 0 , 0 => c\n  | _ => 6"), False),
 ("two reject: two patterns in the catch-all, one scrutinee", G("match a with\n  | 0 => c\n  | _ , _ => 6"), False),
 ("two reject: three patterns", G("match a , b with\n  | 0 , 0 , 0 => c\n  | _ , _ => 6"), False),
 ("two reject: `match a , with`", G("match a , with\n  | 0 , 0 => c\n  | _ , _ => 6"), False),
 ("two reject: `match , b with`", G("match , b with\n  | 0 , 0 => c\n  | _ , _ => 6"), False),
 ("two reject: unbalanced paren in a scrutinee", G("match ( a , b with\n  | 0 , 0 => c\n  | _ , _ => 6"), False),
 ("two reject: the same variable twice", G("match a , b with\n  | 0 , 1 => c\n  | p , p => p"), False),
 ("two narrow: first literals equal mod 2^32, same second literal", G("match a , b with\n  | 4294967296 , 5 => 2\n  | 0 , 5 => 1\n  | _ , _ => c"), False),
 ("two narrow: variables in the catch-all", G("match a , b with\n  | 0 , 1 => c\n  | p , q => p + q"), False),
 ("two narrow: a variable next to a literal", G("match a , b with\n  | 0 , q => q + c\n  | _ , _ => 6"), False),
 ("two narrow: or-pattern in an arm", G("match a , b with\n  | 0 , 0 | 1 , 1 => c\n  | _ , _ => 6"), False),
 ("two narrow: three scrutinees", G("match a , b , c with\n  | 0 , 0 , 0 => 1\n  | _ , _ , _ => 6"), False),
 ("two narrow: tuple scrutinee", G("match ( a , b ) with\n  | ( 0 , _ ) => c\n  | _ => a"), False),
 # the scrutinees are typed apart: a literal-only one is a Nat, so its arithmetic is rejected (lit_probe.py has more)
 ("two: second scrutinee a literal", G("match b , 7 with\n  | 0 , 7 => c\n  | _ , _ => a"), True),
 ("two: both scrutinees literals", G("match 7 , 3 with\n  | 7 , 3 => c\n  | _ , _ => a"), True),
 ("two narrow: 5 - 7 is the Nat 0", G("match 5 - 7 , b with\n  | 0 , 0 => 111\n  | _ , _ => 222"), False),
 ("two narrow: 2^64 is not 0", G("match 18446744073709551615 + 1 , b with\n  | 0 , 0 => 111\n  | _ , _ => 222"), False),
 ("two narrow: 2 - 3 + 1 is 1", G("match 2 - 3 + 1 , b with\n  | 1 , 0 => 111\n  | _ , _ => 222"), False),
 ("two narrow: second scrutinee 5 - 7", G("match b , 5 - 7 with\n  | 0 , 0 => 111\n  | _ , _ => 222"), False),
 # a variable arm named like a keyword of the match syntax (accepted before FE_MATCH; Lean rejects)
 ("reject: variable arm named `with`", G("match a with\n  | with => b"), False),
 ("reject: variable arm named `match`", G("match a with\n  | 0 => 1\n  | match => b"), False),
 ("reject: pair pattern ( with , match )", G("match ( a , b ) with\n  | ( with , match ) => c"), False),
 ("reject: pair pattern ( x , with )", G("match ( a , b ) with\n  | ( x , with ) => c"), False),
 ("reject: pair pattern ( match , y )", G("match ( a , b ) with\n  | ( match , y ) => c"), False),
 # still narrow (FE_MATCH.md, "not done")
 ("narrow: pattern in parens", G("match a with\n  | ( 0 ) => b\n  | _ => c"), False),
 ("narrow: ( match ) + c", G("( match a with\n  | 0 => b\n  | _ => c ) + c"), False),
 ("narrow: 1 + match", G("1 + match a with\n  | 0 => b\n  | _ => c"), False),
 ("narrow: let value, no `;`", G("let u := match a with\n    | 0 => b\n    | _ => c\n  u + 1"), False),
 ("narrow: match h : a", G("match h : a with\n  | 0 => b\n  | _ => c"), False),
]
# random matches: literals from a small set, so redundant arms, missing catch-alls and arity errors are frequent
rnd = random.Random(SEED)
LIT = ["0", "1", "2", "0x1", "3"]
def rnd_one():
    arms = []
    for _ in range(rnd.randint(0, 4)):
        arms.append(" | ".join(rnd.choice(LIT) for _ in range(rnd.choice([1, 1, 2, 2, 3]))))
    arms.append(rnd.choice(["_", "_", "_", "n", "0", "_ , _"]))
    if rnd.random() < 0.1: arms.insert(rnd.randrange(len(arms)), "_")
    return "match " + rnd.choice(["a", "a", "b + c", "( a )"]) + " with\n" + "".join(f"  | {p} => {rnd.choice(['a', 'b', 'c', str(i + 1), 'a + ' + str(i)])}\n" for i, p in enumerate(arms))
def rnd_two():
    arms = []
    for _ in range(rnd.randint(0, 6)):
        arms.append(rnd.choice(LIT + ["_", "_", "_"]) + " , " + rnd.choice(LIT + ["_", "_", "_"]))
    arms.append(rnd.choice(["_ , _", "_ , _", "_ , _", "_ , _", "_", "0 , _", "_ , _ , _"]))
    return "match " + rnd.choice(["a , b", "a , b", "b , c", "a + 1 , ( b )"]) + " with\n" + "".join(f"  | {p} => {rnd.choice(['a', 'b', 'c', str(i + 1), 'b + ' + str(i)])}\n" for i, p in enumerate(arms))
for i in range(N):
    P.append((f"random {i}", G((rnd_one if i % 3 == 0 else rnd_two)().rstrip("\n")), False))

TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
if os.environ.get("MATCH_PROBE_RV_ONLY"): TARGETS = TARGETS[:1]
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = os.environ.get("MATCH_PROBE_TMP") or tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
# Lean: all texts in one file, one namespace each; an error is attributed to the namespace its line is in
lines = pre.split("\n"); span = []
for i, (name, src, must) in enumerate(P):
    a = len(lines) + 1
    lines += [f"namespace P{i}"] + src.split("\n") + [f'#eval ("P{i}", [{", ".join("(m " + str(list(I)) + ").map (·.toNat)" for I in INPS)}])', f"end P{i}"]
    span.append((a, len(lines)))
open(f"{T}/all.lean", "w").write("\n".join(lines) + "\n")
out = subprocess.run([lean, "-DmaxErrors=1000000", f"{T}/all.lean"], capture_output=True, text=True)   # Lean stops at 100 errors by default
lout = out.stdout + out.stderr
errl = [int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error\b", lout)]
assert all(l > len(pre.split("\n")) for l in errl), "Lean rejects the prelude"
assert "maximum number of errors" not in lout
vals = {int(k): re.sub(r"\s", "", v) for k, v in re.findall(r'\("P(\d+)",\s*(\[\[.*?\]\])\)', lout, re.S)}
fails = narrow = acc = 0
for i, (name, src, must) in enumerate(P):
    rej = any(span[i][0] <= l <= span[i][1] for l in errl)
    assert rej or i in vals, f"Lean accepts {name} but printed no value"   # Lean recovers from some errors and still evaluates
    L = "REJ" if rej else "ok"
    n = {}
    for tag, q, b, c in TARGETS:
        code = RC.compiled(q + [f"{D}/{b}", f"{D}/{c}"], src.encode())
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        rs = [RC.output(q + [f"{D}/{b}", f"{T}/c{i}.{tag}"], I) for I in INPS]
        n[tag] = "[" + ",".join("[" + ",".join(str(x) for x in r) + "]" for r in rs) + "]"
    assert len({n[t[0]] is None for t in TARGETS}) == 1, f"the compilers disagree on {name}: {n}"
    NN = "REJ" if n[TARGETS[0][0]] is None else "ok"
    flag = ""
    if L == "REJ" and NN == "ok": flag = "  <== GAP"; fails += 1
    elif L == "ok" and NN == "REJ":
        if must: flag = "  <== REJECTED (a supported form)"; fails += 1
        else: flag = "  (narrow)"; narrow += 1
    elif L == "ok" and not all(n[t[0]] == vals[i] for t in TARGETS): flag = f"  <== MEANING lean={vals[i]} nano={n}"; fails += 1
    if L == "ok" and NN == "ok": acc += 1
    if flag or not name.startswith("random"): print(f"lean={L:3} nano={NN:3} :: {name}{flag}")
    if flag and name.startswith("random"): print(src)
print(f"match_probe: {len(P)} texts ({N} random, seed {SEED}) on {' '.join(t[0] for t in TARGETS)}: {acc} accepted with Lean's output, {narrow} narrow, {fails} FAIL")
sys.exit(1 if fails else 0)
