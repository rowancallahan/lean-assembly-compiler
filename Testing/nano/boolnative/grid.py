#!/usr/bin/env python3
"""grid.py CHECK DIR : is the planned rewriting of `Bool` safe?  (Testing/notes/BOOL_DESIGN.md)  Nothing is built yet: every program is written twice, as the user would write it
(`Bool`) and as the parser would get it (0 / 1 in a UInt64: BOOL_DESIGN.md, "Rewriting").  If the front end (numrule/check.lean, built as CHECK) accepts the second text, Lean must
accept the FIRST one, and both must compute the same on 4 inputs.  Exit 1 otherwise.  NORULES=1: without the two rules below, which must find wrong accepts.
A condition C: (written, truth test); a value of it: C itself, or `if C then T else F`."""
import collections, os, re, subprocess, sys
from multiprocessing import Pool
T, F0 = "(I (1))", "(I (0))"
val = lambda c: f"(if {c} then {T} else {F0})"   # a comparison as a value
# name: (as a value in Lean, as a value in nano, as a condition in Lean, as a condition in nano)
def cmp(c): return (c, val(c), c, c)
def bol(l, n): return (l, n, l, f"{n} == 1")
C = {"a<b": cmp("a < b"), "k<5": cmp("k < 5"), "5>k": cmp("5 > k"), "k==5": cmp("k == 5"), "k=a": cmp("k = a"), "k<a": cmp("k < a"), "b+1==1": cmp("b + 1 == 1"), "3-5<1": cmp("3 - 5 < 1"), "k-5<1": cmp("k - 5 < 1"),
     "p": bol("p", "p"), "P a": bol("P a", "P a"), "P k": bol("P k", "P k"), "P(b+1)": bol("P (b + 1)", "P (b + 1)"), "true": bol("true", T),
     "&&": ("a < 3 && p", val("a < 3 && p == 1"), "a < 3 && p", "a < 3 && p == 1"), "k&&": ("k < 5 && p", val("k < 5 && p == 1"), "k < 5 && p", "k < 5 && p == 1"), "||P": ("k < 2 || P k", f"(if k < 2 then {T} else P k)", "k < 2 || P k", "k < 2 || P k == 1"),
     "!p": ("!p", val("!(p == 1)"), "!p", "!(p == 1)"), "!<": ("!(k < 5)", val("!(k < 5)"), "!(k < 5)", "!(k < 5)"), "p==q": ("p == q", val("p == q"), "p == q", "p == q"), "p==(<)": ("p == (k < 5)", val(f"p == {val('k < 5')}"), "p == (k < 5)", f"p == {val('k < 5')}"),
     "if": ("(if a < 3 then k < 5 else p)", f"(if a < 3 then {val('k < 5')} else p)", None, None), "ifcall": ("(if P k then p else q)", "(if P k == 1 then p else q)", None, None)}
# places: how the value gets its name `c`, or is used at once ({v} value, {c} condition); the later use {u} sees `c`
P = {"typed": ("let c : Bool := {v}; {u}", "let c : UInt64 := {v}; {u}"), "untyped": ("let c := {v}; {u}", "let c := {v}; {u}"), "result": ("let c := R k a b p q; {u}", "let c := R k a b p q; {u}"),
     "arg": ("let c := N ({v}); {u}", "let c := N ({v}); {u}"), "chain": ("let d : Bool := {v}; let c := d; {u}", "let d : UInt64 := {v}; let c := d; {u}"), "matchtyped": ("let c : Bool := match b with | 1 => {v} | _ => p; {u}", "let c : UInt64 := match b with | 1 => {v} | _ => p; {u}"),
     "matchnum": ("let c : Bool := match b + 1 with | 1 => {v} | _ => p; {u}", "let c : UInt64 := match b + 1 with | 1 => {v} | _ => p; {u}"), "matchuntyped": ("let c := (match b with | 1 => {v} | _ => p); {u}", "let c := (match b with | 1 => {v} | _ => p); {u}"),
     "matchbool": ("let c : Bool := match {v} with | true => q | false => p; {u}", "let c : UInt64 := (let z := {v}; if 1 == z then q else p); {u}"), "matchnumarms": ("let w : UInt64 := match {v} with | true => b | false => k; let c := P w; {u}", "let w : UInt64 := (let z := {v}; if 1 == z then b else k); let c := P w; {u}"),
     "matchlt": ("let w : UInt64 := match {v} with | true => b | false => a; let c := p; if 1 < w then 9 else {u}", "let w : UInt64 := (let z := {v}; if 1 == z then b else a); let c := p; if 1 < w then 9 else {u}"),
     "iflt": ("let w : UInt64 := if {c} then b else a; let c := p; if 1 < w then 9 else {u}", "let w : UInt64 := if {c} then b else a; let c := p; if 1 < w then 9 else {u}"), "ifopen": ("let w := if {c} then 3 else k; let c := p; if w - 5 < 1 then 9 else {u}", "let w := if {c} then 3 else k; let c := p; if w - 5 < 1 then 9 else {u}")}
U = {"if": ("if c then a else 7", "if c == 1 then a else 7"), "ifk": ("if c then k else a", "if c == 1 then k else a"), "k+a": ("if c then k + a else k", "if c == 1 then k + a else k"), "!": ("if !c && a < 3 then a else 7", "if !(c == 1) && a < 3 then a else 7"),
     "==true": ("if c == true then a else 7", f"if c == {T} then a else 7"), "=q": ("if c = q then a else 7", "if c = q then a else 7"), "∧": ("if c ∧ k < 5 then a else 7", "if c = 1 ∧ k < 5 then a else 7"), "arg": ("hb c", "hb c"), "arg k": ("hb c + k", "hb c + k"),
     "match": ("match c with | true => a | false => k", "let z := c; if 1 == z then a else k"), "k-5": ("if k - 5 < 1 then a else 7", "if k - 5 < 1 then a else 7"), "unused": ("k", "k")}
# RULE 1: `a < b`, `a = b`, `∧`, `¬` are propositions.  They become a Bool only where Bool is asked for; not in these places
PROP = {"a<b", "k<5", "5>k", "k=a", "k<a", "3-5<1", "k-5<1", "if"}
OPEN = {"untyped", "matchuntyped"}
# RULE 2: the scrutinee of a match on a Bool is a name or a call.  `match k == 5 with` waits in Lean while `k` is an open number
CALL = {"p", "P a", "P k", "P(b+1)", "true"}; SCRUT = {"matchbool", "matchnumarms", "matchlt"}
NORULES = os.environ.get("NORULES") == "1"   # self-test: without the two rules the grid must find wrong accepts
refused = lambda c, p: not NORULES and (c in PROP and p in OPEN or p in SCRUT and c not in CALL)
K = ("let k := 3; ", "let k : UInt64 := 3; ")
IT = [(k, c, p, u) for k in range(2) for c in C for p in P for u in U if not (p in ("iflt", "ifopen") and C[c][2] is None) and not refused(c, p)]
HL = "def I (a : UInt64) : UInt64 := a\ndef P (y : UInt64) : Bool := y % 4 == 0\ndef N (c : Bool) : Bool := !c\ndef hb (c : Bool) : UInt64 := if c then 5 else 6\n"
HN = f"def I (a : UInt64) : UInt64 := a\ndef P (y : UInt64) : UInt64 := {val('y % 4 == 0')}\ndef N (c : UInt64) : UInt64 := {val('!(c == 1)')}\ndef hb (c : UInt64) : UInt64 := if c == 1 then 5 else 6\n"
def text(i, w, sfx):
    k, c, p, u = IT[i]; ty = ("Bool", "UInt64")[w]; v, cd = C[c][w], C[c][2 + w] or ""
    s = f"def R{sfx} (k a b : UInt64) (p q : {ty}) : {ty} := {v}\n" if p == "result" else ""
    return s + f"def g{sfx} (a b : UInt64) (p q : {ty}) : UInt64 := {K[k]}{P[p][w].format(v=v, c=cd, u=U[u][w])}\n".replace("R k", f"R{sfx} k")
NM = "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) " + val("rd x 0 == 0") + " " + val("rd x 1 < 9") + ")\n"
IN = [(0, 0), (1, 200), (3, 1), (8, 8)]; B = 300
def job(z):
    CH, D, k0 = z; I = range(k0, min(k0 + B, len(IT))); f = f"{D}/{k0}"
    lines = [text(i, 0, i) for i in I]; open(f + ".lean", "w").write("\n".join(HL.split("\n")) + "".join(lines))
    def lean(name, body): open(name, "w").write(body); r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", name], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr; return r.stdout
    own = [i for i, t in zip(I, lines) for _ in range(t.count("\n"))]; bad = {own[int(x) - 5] for x in re.findall(r"\.lean:(\d+):\d+: error", lean(f + ".lean", HL + "".join(lines)))}
    for i in I: open(f"{D}/p{i}", "w").write(HN + text(i, 1, "") + NM)
    open(f + ".list", "w").write("".join(f"{D}/p{i}\n" for i in I)); open(f + ".ins", "w").write("".join(f"{a} {b}\n" for a, b in IN))
    v = [l.split(" ", 1)[1].strip() for l in subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(v) == len(I)
    ok = [i for i in I if i not in bad]; out = lean(f + "v.lean", HL + "".join(text(i, 0, i) for i in ok) + "".join(f'#eval IO.println s!"V {i} ' + ";".join(f"{{(g{i} {a} {b} ({a} == 0) ({b} < 9)).toUInt8}}" for a, b in IN) + '"\n' for i in ok))
    L = {int(a): b for a, b in re.findall(r"^V (\d+) (.*)$", out, re.M)}; assert set(L) == set(ok), out[:500]
    return [(i, L.get(i), x) for i, x in zip(I, v)]
if __name__ == "__main__":
    CH, D = map(os.path.abspath, sys.argv[1:3]); os.makedirs(D, exist_ok=True)
    with Pool(4) as pool: R = [x for l in pool.map(job, [(CH, D, k) for k in range(0, len(IT), B)], chunksize=1) for x in l]
    acc = [(i, l, x[5:]) for i, l, x in R if x.startswith("ok")]; W = [i for i, l, _ in acc if l is None]; V = [i for i, l, x in acc if l is not None and l != x]
    print(f"{len(R)} programs; Lean accepts {sum(l is not None for _, l, _ in R)}; nano would accept {len(acc)}; wrong accepts {len(W)}; wrong values {len(V)}; valid ones refused {dict(collections.Counter(x for _, l, x in R if l is not None and not x.startswith('ok')))}")
    for S in (W, V):
        for n in range(4):
            if S: print("  by", ("k", "condition", "place", "use")[n], dict(collections.Counter(IT[i][n] for i in S).most_common(14)))
        for i in S[:4]: print(IT[i], "\n   ", text(i, 0, "").strip().replace("\n", " ⏎ "), "\n   ", text(i, 1, "").strip().replace("\n", " ⏎ "), [(l, x) for j, l, x in acc if j == i])
    n = collections.Counter(IT[i][2] for i, _, _ in acc); print("  accepted by place", dict(n)); sys.exit(1 if W or V else 0)
