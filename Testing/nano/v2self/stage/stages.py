#!/usr/bin/env python3
"""stages.py check|list WORKDIR [LAKE] : every must-reject program is refused by the stage it was written for.  UNPROVEN test glue.
A test that only looks for "no code" can pass for a wrong reason: another check refuses the program first and the one under test is never reached.
The programs: the FIXED texts of the tests that nano refuses (not the random ones).  stages.txt has a line per text, `HASH SET/NAME STAGE`, with the stages of
stage.lean.  The capacity tests go through the compiler itself (the front end of stage.lean has no capacities): its own source with another `m`, compiled by B2.bin.
`check` fails on
* a program that another stage refuses than stages.txt says, a refused program that is not there, a line whose program is gone or accepted now;
* a program that two checks refuse (`number+owner`): it does not test either of them;
* a safety program refused by another stage than SAFETY says (this table is written by hand).
`list` writes stages.txt from what the stages say: READ THE DIFF, a new line claims that the test is meant for this stage.
LAKE: a .lake directory with the modules already built (numrule/run.sh makes one).  Needs lean, lake, cc.  Testing/notes/TEST_AUDIT.md, section 6."""
import collections, glob, hashlib, os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); V = os.path.dirname(H); TOP = os.path.abspath(f"{V}/../../.."); LIST = f"{H}/stages.txt"
# SET -> the stage that must refuse every refused program of the set
SAFETY = {"alias": "owner", "cap_regress": "c-parser", "def_cap": "c-parser", "def_cap/locals": "c-codegen", "strictgaps/g": "name", "strictgaps/al": "name"}
EXCEPT = {"strictgaps/g14": "parser", "strictgaps/al1": "types", "strictgaps/al2": "types"}   # two defs of one name: the parser looks names up; `def true`: a value of `Bool`
sha = lambda b: hashlib.sha256(b).hexdigest()[:12]
def part(f, end, argv):
    """the names a test script defines before its first line that matches `end`: its programs"""
    s = re.split(end, open(f).read()); assert len(s) > 1, (f, end); ns = {"__file__": f, "__name__": "part"}; old, sys.argv = sys.argv, argv; sys.path.insert(0, os.path.dirname(f))
    try: exec(s[0], ns)
    finally: sys.argv = old
    return ns
def programs(W):
    P = {}
    def add(n, t):
        t = t if isinstance(t, bytes) else t.encode(); assert n not in P, n; P[n] = t
    # the fixed sets of the step `terms`: the probe scripts, feat_hand/*.txt, probeset
    subprocess.run([sys.executable, f"{TOP}/Testing/nano/expr/terms.py", "fast", f"{W}/terms"], env=dict(os.environ, DUMP=f"{W}/dump"), check=True, stdout=subprocess.DEVNULL)
    for f in sorted(glob.glob(f"{W}/dump/*/*")):   # not the two sets of random programs
        if "/ctr_fuzz/" not in f and "/asc_fuzz/" not in f: add(os.path.relpath(f, f"{W}/dump"), open(f, "rb").read())
    for f in sorted(glob.glob(f"{V}/fuzz/alias/*.lean") + glob.glob(f"{V}/strictgaps/probes/*.lean") + glob.glob(f"{TOP}/Testing/nano/listparam/*.lean")):
        add(f"{os.path.basename(os.path.dirname(f)).replace('probes', 'strictgaps')}/{os.path.basename(f)[:-5]}", open(f, "rb").read())
    for i, p in enumerate(part(f"{V}/fuzz/kw_probe.py", r"(?m)^with Pool", ["", W])["P"]): add(f"kw_probe/p{i}", p[3])
    ns = part(f"{V}/fuzz/syntax_regress.py", r"(?m)^W = tempfile", [""])
    for i, p in enumerate(ns["CASES"] + ns["REJ_NANO_ONLY"]): add(f"syntax_regress/p{i}", p[1])
    ns = part(f"{V}/boot/neg_widths.py", r"(?m)^run = ", ["", ""])
    for k, t in (ns["NEG"] | ns["POS"]).items(): add(f"neg_widths/{k}", t)
    ns = part(f"{V}/parcap/cap_regress.py", r"(?m)^b = open", ["", "", "", ""])
    for k in (63,): add(f"cap_regress/k{k}", ns["src"](k))
    ns = part(f"{V}/parcap/def_cap.py", r"(?m)^def case", ["", W])
    for n, f, k, acc in ns["CASES"]:
        if not acc: add("def_cap/" + n.replace(" ", "_"), f(k)[0])
    return P
DRIVER = """def zq (b : Buf) : UInt64 := if bsize b == 0 then 0 else 1
def m (x : List UInt8) : List UInt8 :=
  let a := s10 x; let a0 := zq a; let b := t10 a; let b0 := zq b; let c := y16 b; let c0 := zq c; let d := u10 c; let d0 := zq d; let e := o41 d;
  put (put (put (put (put (put [] (l10 x)) a0) b0) c0) d0) (zq e)
"""
def compiler_stages(W, P):
    """name -> the first stage of the compiler that refuses"""
    src = open(f"{V}/self_S_input.txt").read(); open(f"{W}/d.src", "w").write(src[:src.rindex("def m (x")] + DRIVER)
    subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{W}/nanorun"], check=True)
    def run(code, i, o):
        if os.path.exists(o): os.remove(o)
        env = {k: x for k, x in os.environ.items() if code.endswith("/B2.bin") or k != "NANO_ACCEPTED"}      # the driver d.bin has an output for refused programs too
        r = subprocess.run([f"{W}/nanorun", code, i, o, "1024"], capture_output=True, text=True, env=env); st = "refused" if "nano: program refused" in r.stderr else int(re.search(r"status (-?\d+)", r.stderr)[1])
        return st, open(o, "rb").read() if os.path.exists(o) else b""
    assert run(f"{V}/B2.bin", f"{W}/d.src", f"{W}/d.bin") [1], "the driver does not compile"
    def one(a):
        i, n = a; f = f"{W}/c{i}"; open(f, "wb").write(P[n]); st, code = run(f"{V}/B2.bin", f, f + ".o"); assert st in (0, "refused"), (n, st)
        if code: return n, "ok"
        st, b = run(f"{W}/d.bin", f, f + ".s"); assert st == 0 and len(b) == 6, (n, st, b)
        return n, ["c-layout", "c-lexer", "c-desugar", "c-parser", "c-number", "c-owner", "c-codegen"][(list(b) + [0]).index(0)]
    with ThreadPoolExecutor(os.cpu_count()) as ex: return dict(ex.map(one, enumerate(sorted(P))))
def main():
    mode, W = sys.argv[1], os.path.abspath(sys.argv[2]); assert mode in ("check", "list"), __doc__
    os.makedirs(f"{W}/p", exist_ok=True); os.makedirs(f"{W}/pkg", exist_ok=True); open(f"{W}/pkg/lean-toolchain", "w").write(open(f"{TOP}/lean-toolchain").read())
    open(f"{W}/pkg/lakefile.toml", "w").write(f'name = "stage"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{TOP}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "stage"\nsrcDir = "{H}"\nroot = "stage"\n')
    if len(sys.argv) > 3 and not os.path.exists(f"{W}/pkg/.lake"): shutil.copytree(sys.argv[3], f"{W}/pkg/.lake")
    subprocess.run(["lake", "build", "stage"], cwd=f"{W}/pkg", check=True, stdout=subprocess.DEVNULL)
    P = programs(W); big = {n: P.pop(n) for n in list(P) if n.startswith(("cap_regress/", "def_cap/"))}
    first = {}
    for n in sorted(P): first.setdefault(P[n], n)   # one line per text
    ns = sorted(first.values())
    for i, n in enumerate(ns): open(f"{W}/p/{i}", "wb").write(P[n])
    J = os.cpu_count(); ps = []
    for j in range(J):
        open(f"{W}/l{j}", "w").write("".join(f"{W}/p/{i}\n" for i in range(j, len(ns), J)))
        ps.append(subprocess.Popen([f"{W}/pkg/.lake/build/bin/stage", f"{W}/l{j}"], stdout=open(f"{W}/o{j}", "w")))
    assert [p.wait() for p in ps] == [0] * J
    S = {ns[int(os.path.basename(f))]: s for j in range(J) for f, s in (l.split() for l in open(f"{W}/o{j}"))}; assert len(S) == len(ns), (len(S), len(ns))
    S |= compiler_stages(W, big); P |= big; bad = []
    now = {sha(P[n]): (n, s) for n, s in S.items() if s != "ok"}; hit = set()
    for n, s in now.values():
        if "+" in s: bad.append(f"MASKED {n}: refused by {s}, it tests neither")
        for k in (n.split("/")[0], re.match(r"[^/]*/[a-z]*", n)[0], "def_cap/locals" if n.endswith("_locals") else ""):
            if k in SAFETY: hit.add(k); want = EXCEPT.get(n, SAFETY[k])
            else: continue
            if s != want and not (k == "def_cap" and n.endswith("_locals")): bad.append(f"SAFETY {n}: refused by {s}, not by {want}")
    assert hit == set(SAFETY), f"no refused program in {set(SAFETY) - hit}"
    for n in S:
        if S[n] == "ok" and (n in big or n.endswith("_bad") or n.startswith("alias/same_")): bad.append(f"SAFETY {n}: accepted")
        if S[n] != "ok" and n.startswith("alias/") and n.endswith("_ok"): bad.append(f"SAFETY {n}: refused by {S[n]}, but it is the accepted twin")
    if mode == "list": open(LIST, "w").write("".join(f"{h} {n} {s}\n" for h, (n, s) in sorted(now.items(), key=lambda x: x[1])))
    old = {h: (n, s) for h, n, s in (l.split() for l in open(LIST))}
    for h in sorted(old.keys() | now.keys(), key=lambda h: (now.get(h) or old[h])):
        if h not in now: bad.append(f"GONE {old[h][0]}: no longer refused, or no longer a test (was {old[h][1]})")
        elif h not in old: bad.append(f"NEW {now[h][0]}: refused by {now[h][1]}, not in stages.txt")
        elif old[h][1] != now[h][1]: bad.append(f"CHANGED {now[h][0]}: refused by {now[h][1]}, stages.txt says {old[h][1]}")
    print("\n".join(bad[:60])); c = collections.Counter(s for _, s in now.values())
    print(f"stages: {len(S)} programs, {len(now)} refused (" + ", ".join(f"{s} {k}" for s, k in c.most_common()) + f"): {len(bad)} findings"); sys.exit(1 if bad else 0)
if __name__ == "__main__": main()
