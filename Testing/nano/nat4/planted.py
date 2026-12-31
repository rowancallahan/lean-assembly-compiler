#!/usr/bin/env python3
"""planted.py DIR : mistakes in the trial rules for `Nat`'s operations, one at a time; fuzz4.py must notice each and find nothing without one.  DIR: checkout of build.sh, used for nothing else."""
import os, subprocess, sys
D = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); N = os.environ.get("N", "1500")
P, U, S = "Nano/Parser/ParSpec.lean", "Nano/Parser/NumSpec.lean", "Nano/Main/SemCore.lean"
M = [("+ wraps", S, "if a.toNat + b.toNat < 2 ^ 64 then .ok [.w (a + b)] else .error .big", ".ok [.w (a + b)]"),
 ("* wraps", S, "if a.toNat * b.toNat < 2 ^ 64 then .ok [.w (a * b)] else .error .big", ".ok [.w (a * b)]"),
 ("- wraps", S, ".ok [.w (if a < b then 0 else a - b)]", ".ok [.w (a - b)]"),
 ("/ by 0 as the machine does it", S, "  | 14, [.w a, .w b] => .ok [.w (a / b)]", "  | 14, [.w a, .w b] => .ok [.w (if b = 0 then 0 - 1 else a / b)]"),
 ("% by 0 is 0", S, "  | 15, [.w a, .w b] => .ok [.w (a % b)]", "  | 15, [.w a, .w b] => .ok [.w (if b = 0 then 0 else a % b)]"),
 ("Nat and UInt64 mix", P, "if isNum tb ∧ ta.join tb = some (.s .nt) then", "if isNum tb then"),
 ("the operator on Nats is the one on words", P, "if isU ta ∧ isU tb then pLoop f cx minp (.bin op a b) (.s .uw) r' nx'", "if isU ta ∧ isU tb then pLoop f cx minp (.bin op a b) (.s .uw) r' nx'\n            else if isNum tb ∧ ta.join tb = some (.s .nt) then pLoop f cx minp (.bin op a b) (.s .nt) r' nx'"),
 ("a late type at an operator on Nats", U, "    let t ← (join (ev b) p q).map opT\n", "    let t ← (join false p q).map opT\n"),
 ("a waiting number in the value of a typed `let`", U, "  | .prim q [a, b] => decide (10 < q) && (isC a || isC b)\n", "")]
E = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin:") + os.environ["PATH"], SHOW="1")
def run():
    subprocess.run(["lake", "build", "check"], cwd=D + "/chk", env=E, check=True, capture_output=True, text=True)
    for k in ([], ["order"]):
        o = subprocess.run([sys.executable, H + "/fuzz4.py", D + "/chk/.lake/build/bin/check", E.get("TMP4", "/tmp/nat4p"), "31", N] + k, env=E, capture_output=True, text=True); assert "wrong accepts" in o.stdout, o.stderr[-1500:]
        if o.returncode: return (k or ["dense"])[0] + ": " + o.stdout.splitlines()[0].split("; ")[-1]
    return None
miss = 0
for name, f, a, b in [("NO MISTAKE", P, "", "")] + M:
    p = f"{D}/{f}"; s = open(p).read(); assert not a or s.count(a) == 1, (name, s.count(a))
    try: open(p, "w").write(s.replace(a, b) if a else s); r = run()
    finally: open(p, "w").write(s)
    ok = (r is None) == (name == "NO MISTAKE"); miss += not ok; print("ok  " if ok else "NOT NOTICED" if r is None else "BROKEN", name, r or "", flush=True)
print("planted ended, not noticed:", miss); sys.exit(miss > 0)
