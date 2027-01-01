#!/usr/bin/env python3
"""planted.py DIR : 13 mistakes planted into the trial rules, one at a time; cases.py must notice each (a WRONG program), and must find 0 without a mistake.
With names of mistakes behind DIR only these, with six times as many programs.
DIR: a checkout of build.sh, used for nothing else (its rule files are changed and put back)."""
import os, re, subprocess, sys
D = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); ONLY = sys.argv[2:]
T, F = "Nano/Lexer/TypSpec.lean", "Nano/Lexer/FunSpec.lean"
M = [("a superfluous row is accepted", T, "if useful ss 10000 cs rows p then allNew", "if true then allNew"),
 ("a missing row is accepted", T, "let last := !useful ss 10000 cs rows' (cs.map fun _ => P.any WILD)", "let last := !useful ss 10000 cs rows' (cs.map fun _ => P.any WILD) || !(splitTok r).isSome || (r.takeWhile (· != ROX)).length == r.length"),
 ("numbers count as all numbers", T, "let dflt := rows.filterMap fun r => match r with | .any _ :: r => some r | _ => none", "let dflt := rows.filterMap fun r => match r with | .any _ :: r => some r | .lit _ :: r => some r | _ => none"),
 ("the fields of a constructor in reverse", T, "l.map fun f => sub w (dot f.name)", "l.reverse.map fun f => sub w (dot f.name)"),
 ("a name of `A | B` always from A", T, "| (t, v) :: r => [6] ++ condW t ++ v ++ [34] ++ altW r ++ [7]", "| (_, v) :: _ => v"),
 ("`A | B` tests only A", T, "| t :: r => [6] ++ condW t ++ ONE ++ [34] ++ orP r ++ [7]", "| t :: _ => andW t"),
 ("a name twice in a row", T, "(b.filter fun (y, _, _) => y == x).length == 1 &&", "true &&"),
 ("a constructor's name as a variable", T, "(if okVar ss a = true then some (.any a, r) else none)", "some (.any a, r)"),
 ("the test of the last constructor left out", T, "(if isM ss c ∧ 1 < nCon ss c then", "(if isM ss c ∧ i + 1 < nCon ss c then"),
 ("a pattern with arguments without ( )", T, "else if at' then none\n", "else if false then none\n"),
 ("rows of different types", T, "k ≠ ROX ∨ (t ≠ 0 ∧ norm t ≠ norm s.c)", "k ≠ ROX"),
 ("every number is 1 in a test", T, "| .lit l => ([(w, l)], [])", "| .lit _ => ([(w, [5, 1, 0, 0, 0, 0, 0, 0, 0])], [])"),
 ("the second scrutinee's fields for the first", T, "let sc := (s.env.take n).reverse\n", "let sc := s.env.take n\n")]
E = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin:") + os.environ["PATH"], SHOW="1", GAPS="0", J=os.environ.get("J", "2"), OKF=D + "/chk/okf.json")  # cases.py: "deep" writes it, "nest" reads it
def run():
    subprocess.run(["lake", "build", "check"], cwd=D + "/chk", env=E, check=True, capture_output=True, text=True)
    for part, every in [("fixed", 1), ("tables", 60), ("deep", 60), ("fields", 25), ("names", 9), ("nest", 40), ("muts", 60)]:
        o = subprocess.run([sys.executable, H + "/cases.py", D + "/chk/.lake/build/bin/check", part, str(max(1, every // 6) if ONLY else every)], env=E, capture_output=True, text=True); assert o.returncode in (0, 1) and "WRONG" in o.stdout, o.stderr[-1500:]
        n = int(re.search(r"WRONG (\d+)", o.stdout)[1])
        if n: return part, n
    return None
TWICE = ("a name twice in a row", "rows of different types")  # another check refuses these programs too (DsSpec.dsM; the types of the rows once more): checked with programs by hand, 2027-01-01
miss = 0
for name, f, a, b in [("NO MISTAKE", T, "", "")] + M:
    if ONLY and not any(x in name for x in ONLY): continue
    p = f"{D}/{f}"; s = open(p).read(); assert name == "NO MISTAKE" or s.count(a) == 1, (name, s.count(a))
    try: open(p, "w").write(s.replace(a, b) if a else s); r = run()
    finally: open(p, "w").write(s)
    ok = (r is None) == (name == "NO MISTAKE" or name in TWICE); miss += not ok; print("ok  " if ok and name not in TWICE else "ok, held by another check" if ok else "NOT NOTICED" if r is None else "BROKEN", name, "" if r is None else f"({r[0]}: {r[1]})", flush=True)
print("planted ended, not noticed:", miss); sys.exit(miss > 0)
