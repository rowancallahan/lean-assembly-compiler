#!/usr/bin/env python3
"""grid.py CHECK DIR [EVERY] : the design of `Option` (Testing/notes/OPTION_DESIGN.md) before any code: value x place x use, each program twice: as a user writes it (for Lean), and as the pairs and
numbers the types stage would write (for Lean and for nano's front end, CHECK = numrule/check.lean).  `none` = (0, 0), `some a` = (1, a); `I (a : UInt64) : UInt64 := a` stands for nano's `@`.
Must hold: nano accepts the pairs => Lean accepts the user's text, with the same result on 4 inputs; and the result does not depend on the payload word of `none` (POISON: 99, 98, 97, … instead of 0).
The two rules the design adds are in RULE; NORULES=1 runs only the programs that they refuse and shows what they are for.  Exit 1 on a wrong accept, a wrong value, or if a payload is seen."""
import collections, os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../enumnative"); import both
PLANT = os.environ.get("PLANT")   # a planted mistake: `eq` compares the payload of `none`, `tag` tests for the wrong constructor, `swap` (sums.py) exchanges two fields
NONE = "(I (0), I (@Z))"; some = lambda e: f"(I (1), I ({e}))"
# values: (Lean, pairs, may it stand where no type is expected?)
V = {"o": ("o", "(ot, ov)", 1), "f a": ("f a", "f a", 1), "f k": ("f k", "f k", 1), "f (b+1)": ("f (b + 1)", "f (b + 1)", 1), "f (k+1)": ("f (k + 1)", "f (k + 1)", 1),
 "none": ("none", NONE, 0), ".none": (".none", NONE, 0), "some a": ("some a", some("a"), 0), ".some": (".some b", some("b"), 0), "some 3": ("some 3", some("3"), 0), "some k": ("some k", some("k"), 0), "some k+a": ("some (k + a)", some("k + a"), 0),
 "some 3-5": ("some (3 - 5)", some("3 - 5"), 0), "some <<<": ("some (3 <<< a)", some("3 <<< a"), 0), "some h": ("some (h (a + 1))", some("h (a + 1)"), 0), "some if": ("some (if a < b then 3 else a)", some("if a < b then 3 else a"), 0),
 "if s n": ("(if a < b then some a else none)", f"(if a < b then {some('a')} else {NONE})", 0), "if n s": ("(if a < b then none else some b)", f"(if a < b then {NONE} else {some('b')})", 0), "if 3 o": ("(if k < 5 then some 3 else o)", f"(if k < 5 then {some('3')} else (ot, ov))", 0),
 "if o f": ("(if a < 3 then o else f (b + 1))", "(if a < 3 then (ot, ov) else f (b + 1))", 1), "if n 3-5": ("(if a < b then none else some (3 - 5))", f"(if a < b then {NONE} else {some('3 - 5')})", 0)}
T2 = "UInt64 × UInt64"
def mt(z, n, s, bare=False):
    """`match z with | none => n | some x => s` and its pairs; z, n, s: (Lean, pairs)"""
    return f"match {z[0]} with | none => {n[0]} | some x => {s[0]}", (f"if 0 == dt then {n[1]} else let x := dv; {s[1]}" if bare else f"let z := {z[1]}; let (zt, zv) := z; if 0 == zt then {n[1]} else let x := zv; {s[1]}")
x = lambda a: (a, a); v = ("{v}", "{v}"); d = ("d", "(dt, dv)")
SP = " let (dt, dv) := d;"
def let(ty, val, how):   # how: 1 the place expects an Option
    return (f"let d{' : Option UInt64' if ty else ''} := {val[0]}; {{u}}", f"let d := {val[1]};{SP} {{u}}", how)
par = lambda t: tuple(f"({y})" for y in t)
P = {"typed": let(1, v, 1), "untyped": let(0, v, 0), "result": let(0, x("R k a b o") if 0 else ("R k a b o", "R k a b (ot, ov)"), 1), "arg": let(0, x("n1 ({v})"), 1), "loop": let(0, x("l1 4 ({v}) a"), 1),
 "chain": ("let e : Option UInt64 := {v}; let d := e; {u}", f"let e := {{v}}; let d := e;{SP} {{u}}", 1), "if typed": let(1, x("if a < b then {v} else f b"), 1), "if untyped": let(0, x("if a < b then {v} else f b"), 0),
 "num typed": let(1, x("match b + 1 with | 1 => {v} | _ => f b"), 1), "num untyped": let(0, x("(match b with | 1 => {v} | _ => f b)"), 0),
 "m typed": let(1, mt(("f b", "f b"), v, ("some x", some("x"))), 1), "m typed 2": let(1, mt(("f b", "f b"), ("none", NONE), v), 1), "m untyped": let(0, par(mt(("f b", "f b"), v, x("f x"))), 0),
 "field": ("let s : S := ⟨a, {v}, b⟩; let d := s.o; {u}", f"let s := (I (a), ({{v}}, I (b))); let (sx, sr) := s; let (so, sy) := sr; let (st, sv) := so; let d := (st, sv);{SP} {{u}}", 1),
 "scrut": ("let w : UInt64 := match {v} with | none => 3 | some x => x; let d := f a; if 1 < w then 9 else {u}", f"let w : UInt64 := let z := {{v}}; let (zt, zv) := z; if 0 == zt then 3 else let x := zv; x; let d := f a;{SP} if 1 < w then 9 else {{u}}", 0)}
B = lambda n, s: mt(d, x(n), x(s), True)
U = {"x": B("7", "x"), "x+k": B("a", "x + k"), "x<1": B("1", "if x < 1 then 5 else x"), "1<x": B("1", "if 1 < x then 5 else x"), "64+x": B("1", "match 64 + x with | 67 => 1 | _ => x"), "x>>>": B("k", "x >>> 1"), "3-5": B("3 - 5", "x"), "f x": ("match d with | none => 1 | some x => match f x with | none => x | some x => x + 1", "if 0 == dt then 1 else let x := dv; let z := f x; let (zt, zv) := z; if 0 == zt then x else let x := zv; x + 1"),
 "some first": ("match d with | some x => x * 2 | none => b", "if 1 == dt then let x := dv; x * 2 else b"), "_": ("match d with | some x => x | _ => k", "if 1 == dt then let x := dv; x else k"), "some _": ("match d with | none => a | some _ => 4", f"if {int(PLANT == 'tag')} == dt then a else 4"), "lit": ("match d with | some 3 => 1 | some x => x | none => 8", "if 1 == dt then (let y := dv; if y == 3 then 1 else let x := y; x) else 8"),
 "arg": ("hc d + 1", "hc (dt, dv) + 1"), "arg k": ("hc d + k", "hc (dt, dv) + k"), "op": tuple(f"h ({y}) + k" for y in B("3", "x")), "== none": ("if d == none then 1 else 2", "if dt == 0 then 1 else 2"), "!= none": ("if d != none then a else k", "if dt != 0 then a else k"), "= none": ("if d = none then 1 else 2", "if dt == 0 then 1 else 2"),
 "== o": ("if d == o then 1 else 2", "if dt == ot && (dt == 0 || dv == ov) then 1 else 2" if PLANT != "eq" else "if dt == ot && dv == ov then 1 else 2"), "isSome": ("if d.isSome then 1 else 2", "if dt == 1 then 1 else 2"), "getD": ("d.getD a", "(if 0 == dt then a else dv)"), "getD 5": ("d.getD 5 + 1", "(if 0 == dt then I (5) else dv) + 1"), "if let": ("if let some x := d then x + 1 else k", "if 1 == dt then let x := dv; x + 1 else k")}
K = ("let k := 3; ", "let k : UInt64 := 3; ")
IT = [(k, n, p, u) for k in range(2) for n in V for p in P for u in U]
F = "f (a : UInt64) : {T} := if a % 3 == 0 then {n} else {s}\n"
HL = "structure S where\n  x : UInt64\n  o : Option UInt64\n  y : UInt64\ndef h (a : UInt64) : UInt64 := a * 3 + 1\ndef " + F.format(T="Option UInt64", n="none", s="some (a - 1)") + "def n1 (o : Option UInt64) : Option UInt64 := match o with | none => some 5 | some x => if x < 4 then none else some (x + 1)\ndef hc (o : Option UInt64) : UInt64 := match o with | none => 6 | some x => x * 2\ndef l1 : Nat → Option UInt64 → UInt64 → Option UInt64\n  | 0, o, _ => o\n  | n + 1, o, a => match o with | none => l1 n (f a) (a + 1) | some x => l1 n (some (x + a)) a\n"
HN = ("def I (a : UInt64) : UInt64 := a\ndef h (a : UInt64) : UInt64 := a * 3 + 1\ndef " + F.format(T=T2, n=NONE, s=some("a - 1")) + f"def n1 (o : {T2}) : {T2} := let (ot, ov) := o; if 0 == ot then {some('5')} else let x := ov; if x < 4 then {NONE} else {some('x + 1')}\ndef hc (o : {T2}) : UInt64 := let (ot, ov) := o; if 0 == ot then 6 else let x := ov; x * 2\n"
 f"def l1 : Nat → {T2} → UInt64 → {T2}\n  | 0, o, _ => o\n  | n + 1, o, a => let (ot, ov) := o; if 0 == ot then l1 n (f a) (a + 1) else let x := ov; l1 n {some('x + a')} a\n")
def pad(t, z):
    """the unused words: all 0, or (z = 99) 99, 98, 97, … so that no two are alike"""
    p = t.split("@Z"); return "".join(a + (str(z - j if z else 0) if j < len(p) - 1 else "") for j, a in enumerate(p))
def nano(CH, D, T):
    """nano's front end only"""
    from multiprocessing import Pool
    os.makedirs(D, exist_ok=True); open(D + "/ins", "w").write("".join(f"{a} {b}\n" for a, b in both.IN)); n = len(T); [open(f"{D}/p{i}", "w").write(t) for i, t in enumerate(T)]
    for j in range(4): open(f"{D}/l{j}", "w").write("".join(f"{D}/p{i}\n" for i in range(j, n, 4)))
    P = [subprocess.Popen([CH, f"{D}/l{j}", D + "/ins"], stdout=subprocess.PIPE, text=True) for j in range(4)]; O = [p.communicate()[0].splitlines() for p in P]; assert all(p.returncode == 0 for p in P)
    R = {int(l.split(" ", 1)[0].rsplit("/p", 1)[1]): l.split(" ", 1)[1].strip() for o in O for l in o}; assert len(R) == n; return [R[i] for i in range(n)]
def RULE(i):
    """what the types stage would refuse: `none` / `some` / a branch with them where no Option is expected from outside; a scrutinee that is neither a name nor a call"""
    k, n, p, u = IT[i]; return (V[n][2] or P[p][2]) and not (p == "scrut" and n.startswith("if")) and not (p == "scrut" and not V[n][2])
def text(i, w):
    k, n, p, u = IT[i]; val = V[n][w]; T = ("Option UInt64", T2)[w]; o = ("", "let (ot, ov) := o; ")[w]
    return (f"def R (k a b : UInt64) (o : {T}) : {T} := {o}{val}\n" if p == "result" else "") + f"def g (a b : UInt64) (o : {T}) : UInt64 := {K[k]}{o}{P[p][w].replace('{v}', val).replace('{u}', U[u][w])}\n"
M = "def m (x : List UInt8) : List UInt8 := put (put [] (g (rd x 0) (rd x 1) (f (rd x 0)))) (g (rd x 1) (rd x 0) (n1 (f (rd x 1))))\n"
def BASE():
    """in every sample: each use once with the plainest value (`o`, a parameter) at the plainest place (`let d : T := o`), `let k : UInt64`; nano must accept all of them"""
    B = [i for i, (k, n, p, _) in enumerate(IT) if (k, n, p) == (1, "o", "typed")]; assert [IT[i][3] for i in B] == list(U); return B
def main(name="option/grid"):
    CH, W = map(os.path.abspath, sys.argv[1:3]); E = int(sys.argv[3]) if sys.argv[3:] else 1; NR = os.environ.get("NORULES") == "1"
    S = sorted({*range(0, len(IT), E), *BASE()}); I = [i for i in S if RULE(i) != NR]; low = lambda i, z: pad(HN + text(i, 1) + M, z)
    L = [l for l, _ in both.run(CH, W + "/user", [HL + text(i, 0) + M for i in I])]                                       # the user's text in Lean
    R = both.run(CH, W + "/pairs", [low(i, 0) for i in I]); Q = nano(CH, W + "/poison", [low(i, 99) for i in I])       # the pairs: Lean, nano
    bad = collections.Counter(); acc = [n for n, (_, r) in enumerate(R) if r.startswith("ok")]; why = collections.defaultdict(collections.Counter)
    for n in acc:
        nv = R[n][1][5:]; e = "wrong accept" if L[n] is None else "wrong value" if L[n] != nv else "Lean's pairs differ" if R[n][0] != nv else "payload of none seen" if Q[n][5:] != nv or not Q[n].startswith("ok") else ""
        if e:
            bad[e] += 1; [why[e].update([f"{('k', 'value', 'place', 'use')[j]}:{IT[I[n]][j]}"]) for j in range(4)]
            if bad[e] <= 4: print("  BAD", e, IT[I[n]], "|", text(I[n], 0).strip().replace("\n", " ⏎ ")[-300:], L[n], nv)
    ref = collections.Counter(r for l, (_, r) in zip(L, R) if l is not None and not r.startswith("ok"))
    print(f"{name}{' WITHOUT the rules' if NR else ''}: {len(S)} combinations, {len(I)} {'refused by' if NR else 'pass'} the rules; Lean accepts {sum(l is not None for l in L)}, nano {len(acc)}; bad: {dict(bad) or 0}; valid ones nano refuses: {dict(ref)}")
    for e in why: print("  ", e, why[e].most_common(9))
    print("   accepted per value", dict(collections.Counter(IT[I[n]][1] for n in acc))); print("   per place", dict(collections.Counter(IT[I[n]][2] for n in acc))); print("   per use", dict(collections.Counter(IT[I[n]][3] for n in acc)))
    assert NR or E > 9 or len(acc) > 200; lost = {IT[i][3] for i in BASE()} - {IT[I[n]][3] for n in acc if I[n] in BASE()}; assert NR or not lost, f'nano refuses the plainest program with these uses: {lost}'; sys.exit(1 if bad and not NR else 0)
if __name__ == "__main__": main()
