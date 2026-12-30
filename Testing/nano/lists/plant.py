#!/usr/bin/env python3
"""plant.py W [NAME ..]: mistakes planted in the rules of the list stage (LstSpec.lean); cases.txt and 600 random programs (fuzz.py) must notice each one.  Three at a time.  UNPROVEN test glue."""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); R = os.environ.get("SRC", os.path.abspath(H + "/../../..")); W = os.path.abspath(sys.argv[1])
P = {  # name: (old, new)
 "index": ("[6] ++ I ++ [10] ++ ONE ++ [7]", "[6] ++ I ++ [10] ++ ZERO ++ [7]"),
 "start": ("[7] ++ a ++ ZERO", "[7] ++ a ++ ONE"),
 "byte": ("([6, 40] ++ X ++ I ++ [7] ++ ·)", "([6, 40] ++ X ++ [6] ++ I ++ [10] ++ ONE ++ [7, 7] ++ ·)"),
 "b hidden": ("else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none", "else if hid x ts = true ∨ hid t ts = true then none"),
 "t hidden": ("else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none", "else if hid x ts = true ∨ hid b ts = true then none"),
 "x hidden": ("else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none", "else if hid b ts = true ∨ hid t ts = true then none"),
 "dots": ("((ts.drop (x.length - 1)).head? == some 0 || (ts.drop x.length).head? == some 46)", "(ts.drop (x.length - 1)).head? == some 0"),
 "two arms": ("if z1 = z2 then none else", "if z1 = true ∧ z2 = true then none else"),
 "same name": ("(b ≠ t ∨ b = WILD)", "(b ≠ [] ∨ b = WILD)"),
 "ctors": ("!ctors.contains a && ", ""),
 "free call": ("| some j => (skip j r).bind fun e =>", "| some j => if (splitTok ((skip j r).getD [])).any (·.1.head? != some 14) then (body ds x b t k f q r).map (a ++ ·) else (skip j r).bind fun e =>"),
 "t anywhere": ("else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none", "else if a = t ∧ t ≠ [] then (body ds x b t k f q r).map (N ++ X ++ [6] ++ I ++ [10] ++ ONE ++ [7] ++ ·)\n      else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none"),
 "last group": ("(lty 7 (r.drop (x.length + 1))).isSome = true then ts else g)", "(lty 7 (r.drop (x.length + 1))).isSome = true ∧ g = [] then ts else g)"),
 "pattern names": ("(body ds x b t p.2.length (ts.length + 1) [] ts)", "(body ds x [] [] p.2.length (ts.length + 1) [] ts)"),
}
def one(n):
    a, b = P[n]; d = f"{W}/{n.replace(' ', '_')}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/src")
    for x in ("Nano", "Spec"): shutil.copytree(f"{R}/{x}", f"{d}/src/{x}", ignore=lambda p, l: [i for i in l if i in ("Cert", "SrcLink")])
    f = f"{d}/src/Nano/Lexer/LstSpec.lean"; s = open(f).read(); assert s.count(a) == 1, f"the planted mistake no longer fits the rule: {n}"; open(f, "w").write(s.replace(a, b))
    shutil.copytree(W + "/base/.lake", d + "/.lake"); shutil.copy(R + "/lean-toolchain", d)
    open(d + "/lakefile.toml", "w").write(open(W + "/base/lakefile.toml").read().replace(R, d + "/src").replace(f'{d}/src/Testing', f'{R}/Testing'))
    b = subprocess.run(["lake", "build", "check"], cwd=d, capture_output=True, text=True); assert b.returncode == 0, b.stdout[-2000:]
    c = d + "/.lake/build/bin/check"; o1 = subprocess.run([sys.executable, H + "/both.py", c, d + "/c", H + "/cases.txt"], capture_output=True, text=True); assert "cases: " in o1.stdout, o1.stderr[-1000:]
    o2 = subprocess.run([sys.executable, H + "/fuzz.py", c, d + "/f", "600", "7"], capture_output=True, text=True); assert "lists fuzz: " in o2.stdout, o2.stderr[-1000:]
    return n, sum(l.startswith("BAD") for l in o1.stdout.splitlines()), sum(l.lower().startswith("wrong") for l in o2.stdout.splitlines())
if __name__ == "__main__":
    os.makedirs(W + "/base", exist_ok=True); shutil.copy(R + "/lean-toolchain", W + "/base")
    open(W + "/base/lakefile.toml", "w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{R}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{R}/Testing/nano/v2self/numrule"\nroot = "check"\n')
    subprocess.run(["lake", "build", "check"], cwd=W + "/base", check=True, capture_output=True); bad = 0
    with ThreadPoolExecutor(3) as e:
        for n, a, b in e.map(one, sys.argv[2:] or list(P)): print(f"planted {n:12} cases.txt finds {a:3}, fuzz.py {b:3}", "" if a + b else "  NOT FOUND", flush=True); bad += not a + b
    print("lists: every planted mistake is found" if not bad else f"lists: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
