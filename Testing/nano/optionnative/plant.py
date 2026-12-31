#!/usr/bin/env python3
"""plant.py OUT [NAME ...] : planted mistakes (OUT = the folder of run.sh, with its `check` and `code`).  Each is one change in a copy of nano; the tests of this folder must find it.
RULES: a change in the rules; attack.py, then the grids, must report a wrong accept, a wrong value or a program that must be accepted.  CODE: a change in the stage's own source; code.lean must see that it no longer does what
the rules say.  One change is NOT found by a wrong answer: see SCRUT.  Exit 1 if a mistake is not found, or if SCRUT changes something else than the two programs below."""
import glob, os, shutil, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../.."); O = os.path.abspath(sys.argv[1]); sys.path.insert(0, H + "/../enumnative"); import both
RULES = {  # name: (file, old, new).  `anytype` and `onerow` write the type code of `Option UInt64`: 5 (4 is `Nat`)
 "place": ("../Parser/NumSpec", "!(isAt p i && waits f e)", "!(i == 0 && isAt p i && waits f e)"),   # `@` known by its place: the types stage may write a def in front of it
 "body": ("../Parser/NumSpec", "fun d => d.kind == 2 && d.nres == 1", "fun d => d.body matches .loc 0 1"),   # every identity function counts as nano's own, a user's too
 "mark": ("../Parser/ParSpec", " ∨ name.headD 0 = 38 then 2", " then 2"),   # `&`, the one for `Nat`, has no mark
 "drops": ("DotSpec", " ∧ ¬ drops r2 w' then", " then"),   # `deriving` on a type with fields is read and dropped
 "pad": ("TypSpec", "let a := (s.ars.take i).sum\n", "let a := (s.ars.take (i - 1)).sum\n"),
 "tag": ("TypSpec", "  | [i] => 5 :: LexSpec.le8 i\n", "  | [i] => 5 :: LexSpec.le8 (if i = 1 then 0 else if i = 0 then 1 else i)\n"),
 "swap": ("DsSpec", "clets c (k + 1) r", "clets c (if k = 1 then 1 else k + 1) r"),
 "anytype": ("TypSpec", "if n = DotSpec.ON then (if isO ss e then some e else none)", "if n = DotSpec.ON then (if isO ss e then some e else some 5)"),
 "arity": ("TypSpec", " ∨ (r.takeWhile (· == 8)).length ≠ arity ss c i", ""),
 "hide": ("TypSpec", "if okVar ss a && (pieces x.tail).length == 1 then", "if (pieces x.tail).length == 1 then"),
 "field0": ("TypSpec", "let l := if s.ctrs = [] then s.flds else s.flds.tail\n", "let l := s.flds\n"),
 "onerow": ("TypSpec", "if isO ss (c + 1) then some (c + 1, r1) else none", "if isO ss (c + 1) then some (5, r1) else none"),
 "deadnat": ("TypSpec", "if w = 3 then ctrW 0 else", "if w = 3 ∨ w = 35 then ctrW 0 else"),   # the default of a `Nat` field, of a `Buf` field, is a `UInt64`: only `fields` of attack.py finds it
 "deadbuf": ("TypSpec", "if w = 3 then ctrW 0 else", "if w = 3 ∨ w = 36 then ctrW 0 else"),
 "percent": ("Lex2Spec", " || (rest.head? == some 37 && pctW w) then none", " then none"), "four": ("Lex2Spec", "decide (3 < w.length) && !w.any isD", "decide (4 < w.length) && !w.any isD"),   # `value_of%b` is `value_of`, `%`, `b`: ../v2self/fuzz/wordtok.py must find it
 "funany": ("FunSpec", "def isFun (k : UInt64) : Bool := k == 72 || k == 73", "def isFun (k : UInt64) : Bool := decide (71 < k)"),   # any word above 71 stands for `fun`
 "start": ("DsSpec", "if StrSpec.start ts then StrSpec.strs ts else none", "StrSpec.strs ts"),   # `x y def g ..`: x and y become constructors of `Bool`
 "ltneg": ("Lex2Spec", "else match opTable.find? (fun e => e.1.isPrefixOf (c :: r)) with", "else match opTable.find? (fun e => e.1 != [60, 45] && e.1.isPrefixOf (c :: r)) with"),   # `a<-b` is `a < -b`
 "colneq": ("Lex2Spec", "([58, 61, 126], 85), ", ""),   # `:=~~~a` is `:= ~~~a`
 "zeros": ("TypSpec", "if w = 3 then ctrW 0 else", "if w = 3 ∨ w = 35 ∨ w = 36 ∨ w = 37 then ctrW 0 else")}   # the rule before 2026-12-29: a `UInt64` 0 for every field; ../deadarm/deadarm.py must find it
CODE = {"dead": ("Typ", "if w == 35 then t26 (t26 (t314 0 (t219 47 1 o)) 7) 7", "if w == 35 then t315 0 o"),
 "row": ("Typ", "let e := if 2 < t311 u c then k1 else", "let e := if 3 < t311 u c then k1 else"),
 "zero": ("Typ", "(if w == 3 then t315 0 o else", "(if w == 3 then t26 o 15 else")}
# RULE 2 OF THE DESIGN (OPTION_DESIGN.md): a match looks at a name or a call.  Without it for a user's own type (it stays for enums) nano accepts more programs of attack.py, and every one has Lean's values:
# NO TEST HERE SHOWS THAT THE RULE IS NEEDED FOR THEM.  It is kept because the design decides it for all types alike.  The programs, by their scrutinee:
SCRUT = ("TypSpec", "¬ (m = 2 ∧ isM ss s.c = true)", "¬ (m = 2 ∧ isE ss s.c = true)")
MORE = ["match (if a < b then S.circle (b + 1) else S.dot) with", "match (if a < b then S.circle 3 else S.rect 1 (b + 1)) with"]
OTHER = {   # name: (the test that finds it, file, old, new)
 "order": ("enumnative/many.py", "TypSpec", "(62 < nc ss c ∧ i ≠ seen.length)", "(63 < nc ss c ∧ i ≠ seen.length)"),   # with 63 constructors the cases stand in any order; the code then disagrees with the rules
 "copyval": ("structnative/copy.py", "TypSpec", "sub y f.val ++ [13]", "sub y ((flds ss c).headD f).val ++ [13]"),   # `let q := p`: every field gets the first one's value
 "copynum": ("structnative/copy.py", "TypSpec", "(if isM ss c then match row ss c with", "(if isM ss c && isO ss c then match row ss c with")}   # the number of a sum's constructor is not copied
def build(n, exe, src, f, a, b): return both.plant(O, src, n, exe, f, a, b)
def rules(n):
    D, ck = build(n, "check", R, *RULES[n])
    if n == "zeros":   # only Lean's verdict on arms that never run can show it
        q = subprocess.run([sys.executable, H + "/../deadarm/deadarm.py", ck, "-", D + "/z", "0"], capture_output=True, text=True); assert q.returncode == 0 or "WRONG ACCEPT (" in q.stdout, q.stderr[-1500:]; return "found by deadarm.py" if q.returncode else None
    for a in (["../v2self/fuzz/wordtok.py", ck, D + "/w"],) if n in ("percent", "four", "funany", "start", "ltneg", "colneq") else (["attack.py", ck, D + "/a"], ["user.py", ck, D + "/s", "sums", "37"], ["user.py", ck, D + "/g", "grid", "97"]):
        q = subprocess.run([sys.executable, H + "/" + a[0]] + a[1:], capture_output=True, text=True); assert "BAD" in q.stdout or q.returncode == 0, q.stderr[-1500:]
        if q.returncode: return f"found by {a[0]} {' '.join(a[3:])}"
def other(n):
    f, *p = OTHER[n]; D, ck = build(n, "check", R, *p); q = subprocess.run([sys.executable, H + "/../" + f, ck, D + "/m"], env={**os.environ, "QUICK": "1"}, capture_output=True, text=True); assert "BAD: " in q.stdout or q.returncode == 0, q.stderr[-1500:]
    return "found by " + f if q.returncode else None
def code(n):
    D, co = build(n, "code", R, *CODE[n]); L = [p for d in ("attack", "sums") for p in sorted(glob.glob(f"{O}/{d}/p*"))][:600]; assert L; open(D + "/l", "w").write("".join(x + "\n" for x in L))
    k = subprocess.run([co, D + "/l"], capture_output=True, text=True, check=True).stdout.count("DIFFERS"); return f"found by code.lean: {k} texts differ" if k else None
def scrut():
    import attack
    D, ck = build("scrut", "check", R, *SCRUT); T = [t[1:] for t in attack.T]; A = both.run(f"{O}/check/.lake/build/bin/check", D + "/a", T); B = both.run(ck, D + "/b", T); assert [l for l, _ in A] == [l for l, _ in B]
    for (l, v) in B: assert not v.startswith("ok") or v[5:] == l, "a wrong answer without rule 2: the note above is out of date"
    more = [T[i] for i in range(len(T)) if B[i][1].startswith("ok") and not A[i][1].startswith("ok")]; got = sorted(m for m in MORE for t in more if m in t)
    if len(more) != len(MORE) or got != sorted(MORE): print("\n".join(more)); return None
    return f"as written down: {len(more)} programs more, all with Lean's values"
bad = 0; names = sys.argv[2:] or [*RULES, *CODE, *OTHER, "scrut"]
done = O + "/plants.done"; old = open(done).read().split() if os.environ.get("RESUME") == "1" and os.path.exists(done) else []; open(done, "w").write("".join(n + "\n" for n in old))   # RESUME=1: the ones found before are left out
for n in names:
    if n in old: print(f"plant {n}: found in an earlier run"); continue
    r = rules(n) if n in RULES else code(n) if n in CODE else other(n) if n in OTHER else scrut(); print(f"plant {n}: {r or 'NOT FOUND'}", flush=True); bad += not r; open(done, "a").write(n + "\n" if r else ""); shutil.rmtree(f"{O}/plant_{n}")
print(f"plant: {len(names)} planted mistakes, {bad} not as expected"); sys.exit(1 if bad else 0)
