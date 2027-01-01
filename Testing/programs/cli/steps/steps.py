#!/usr/bin/env python3
"""steps.py OUT [N] [SEED]: the tools that take their input in pieces (a trial, Testing/notes/STREAMING.md). OUT is a directory that ../build.sh has filled with wc, tr and expand.
Compiles the steps to OUT/steps/TOOL; then N inputs for each (500), cut at random, also into pieces of 0 and 1 bytes: equal to the whole tool and to the real one?
Then the claim of Claim.lean on N / 5 random cases in Lean; one input larger than 1 MiB; and planted mistakes, each of which must be noticed, those in a step also by the claim."""
import os, random, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); C = os.path.dirname(H); sys.path.insert(0, C); sys.dont_write_bytecode = True
OUT = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 500; SEED = sys.argv[3] if len(sys.argv) > 3 else "1"
A = sys.argv; sys.argv = A[:1]; import fuzz; sys.argv = A
R = fuzz.R; TOOLS = ["wc", "tr", "expand"]; V = f"{C}/../../nano/v2self"; W = f"{OUT}/steps"; os.makedirs(W, exist_ok=True); NR = f"{OUT}/w/nanorun"
def read(p): return open(p).read()
def lib(t): return "".join(read(f"{C}/lib/{l}.lean") for l in re.search("^-- lib: (.*)$", read(f"{C}/tools/{t}.lean"), re.M)[1].split())
def step(t):
    old = read(f"{C}/tools/{t}.lean"); assert old.count("\ndef m ") == 1; return old[:old.index("\ndef m ") + 1] + read(f"{H}/Step.lean") + read(f"{H}/{t}.lean")  # the old tool with another main program
def nano(blob, i, o, mb): r = subprocess.run([NR, blob, i, o, mb], capture_output=True, text=True); assert os.path.getsize(o), (i, r.stderr)
def build(t, text, c, name):
    p = f"{W}/{name}"; open(p + ".lean", "w").write(text); open(p + ".c", "w").write(c); nano(f"{V}/B2.bin", p + ".lean", p + ".rv", "600"); nano(f"{OUT}/w/jx86.bin", p + ".rv", p + ".x86", "1024")
    for o in ("", "_cuts"): subprocess.run(["cc", "-O2", *(["-DCUTS"] if o else []), "-DROOM=2097152", f'-DBLOB="{p}.x86"', p + ".c", "-o", p + o], check=True)
def ref(t, a): f = fuzz.T[t][1]; return f(a, []) if callable(f) else [t, *a]  # wc: the model of POSIX, fuzz.py
def cuts(): return ",".join(map(str, R.choice([[1], [0, 1], [2, 0, 0, 1], [65536], [R.randint(1, 9) for _ in range(5)], [R.choice([0, 1, 1, 2, 3, 7, 40, 500]) for _ in range(9)] + [1]])))
def one(t, name, n):
    """None, or the first difference; how many stops there were"""
    R.seed(SEED + t); stops = full = bad = 0
    for k in range(n):
        a, _, i = fuzz.T[t][0](); k = cuts(); a = [w for w in a if w != "-"]  # the steps take no file operands
        if t == "expand" and R.random() < .02: a = ["-t", "4096"]; i = b"\t" * R.randint(400, 3000) + b"x\n" + i; k = "65536"
        me = subprocess.run([f"{W}/{name}_cuts", *a], input=i, capture_output=True, env={**fuzz.E, "CUTS": k}); whole = subprocess.run([f"{OUT}/{t}", *a], input=i, capture_output=True); real = subprocess.run(ref(t, a), input=i, capture_output=True, env=fuzz.E)
        if t == "expand" and any(int(d) > 65536 for d in re.findall(r"\d+", " ".join(a))):  # our limit, not GNU's: here only the refusal is right
            assert (whole.stdout, whole.returncode) == (b"", 1), (a, whole); real = whole
        s = re.fullmatch(rb"stops (\d+)\n", me.stderr); big = whole.returncode == 3 and len(real.stdout) > 2 ** 21  # the whole tool can't do this one
        if (me.stdout, me.returncode) != (real.stdout, real.returncode) or not big and (me.stdout, me.returncode) != (whole.stdout, whole.returncode) or (me.returncode == 0) != bool(s): return f"{t} {a} on {i[:200]!r}, cut {k}: {me.stdout[-200:]!r} {me.returncode} {me.stderr!r}, whole {whole.stdout[-200:]!r} {whole.returncode}, real {real.stdout[-200:]!r} {real.returncode}", stops
        stops += int(s[1]) if s else 0; full += bool(i); bad += me.returncode != 0
    print(f"{name}: {n} runs equal to the whole tool and to the real one, {full} with input, {bad} refused by all; {stops} times a step stopped and got half its piece", flush=True); return None, stops
# a case for a line that random cases seldom reach: the character before a cut counts for -s
ON_PURPOSE = {"tr": [(["-s", "a"], [b"a", b"a"])]}
def claim(t, text, n):
    """the claim on random cases, in Lean; text: the step"""
    old = subprocess.run([f"{C}/prove.sh", "--spec", t], capture_output=True, text=True, check=True).stdout
    b = lambda l: "[" + ",".join(map(str, l)) + "]"; R.seed(SEED + t + "claim")
    case = lambda a, ps: f"([{','.join(b(w.encode('utf8', 'surrogateescape')) for w in a)}], [{','.join(map(b, ps))}])"
    cases = [case(*c) for c in ON_PURPOSE.get(t, [])]
    while len(cases) < n:
        a, _, i = fuzz.T[t][0](); a = [w for w in a if w != "-"]; i = i[:R.choice([0, 1, 9, 60, 300])]; ps = []
        while i: k = R.choice([0, 0, 1, 1, 2, 5, 30, 300]); ps.append(i[:k]); i = i[k:]
        cases.append(case(a, ps))
    f = f"{W}/{t}_claim.lean"; open(f, "w").write(old + "\nnamespace Step\n" + text[text.index("-- What every step has"):] + read(f"{H}/Claim.lean") + "\nend Step\n" + "\n".join(f"#eval if (fun (q : List (List UInt8) × List (List UInt8)) => Step.good q.1 q.2) {c} then \"good\" else \"BAD\"" for c in cases) + "\n")
    r = subprocess.run(["lean", "-DwarningAsError=false", "-Dlinter.all=false", "-DmaxRecDepth=100000", f], capture_output=True, text=True, cwd=W); assert "error" not in r.stdout + r.stderr, (r.stdout + r.stderr)[:1500]
    g, x = r.stdout.count('"good"'), r.stdout.count('"BAD"'); assert g + x == n, r.stdout[-500:]; return x
PLANTS = [("wc", 0, "newlines (len' x) x p (len x) a", "newlines (len' x) x p (len x) 0"), ("wc", 0, "wordCount (len' x) x p (len x) w b", "wordCount (len' x) x p (len x) 0 b"), ("wc", 0, "inWord (len' x) x p (len x) w\n", "inWord (len' x) x p (len x) 0\n"),
    ("tr", 0, "(if i == e + 5 then 256 else rd x (e + 5))", "256"), ("tr", 0, "else goOn n x d t s a b (i + 1) e c (put o c)", "else goOn n x d t s a b (i + 1) e (rd x i) (put o c)"),
    ("expand", 0, "(if i == e + 5 then 0 else word 8 x (e + 5))", "0"), ("expand", 1, "else { MUST(z > 1); z /= 2; }", "else { MUST(z > 1); o += z; }"), ("tr", 1, "memcpy(state, e - z, z); states = z;", "if (!states) memcpy(state, e - z, z); states = z;"),
    ("wc", 1, "MUST(step(1, piece, 0));", "")]
if __name__ == "__main__":
    assert N >= 500, "with less, planted mistakes are missed"; c = read(f"{H}/step_x86.c"); fails = 0
    for t in TOOLS:
        build(t, lib(t) + step(t), c, t); bad, stops = one(t, t, N); assert t != "expand" or stops or bad
        if bad: print("DIFFERENT", bad); fails += 1
        x = claim(t, step(t), N // 5); print(f"{t}: the claim in Lean, {N // 5 - x} random cases hold, {x} do not"); fails += x > 0
    big = random.Random(1).randbytes(1 << 20) * 40 + b"some words\n" * 100000
    for t, a in (("wc", []), ("tr", ["-s", "a-z", "A-Z"]), ("expand", [])):
        me = subprocess.run([f"{W}/{t}", *a], input=big, capture_output=True); assert me.returncode == 0 and me.stdout == subprocess.run(ref(t, a), input=big, capture_output=True, env=fuzz.E).stdout, t; print(f"{t}: {len(big)} bytes, equal to the real one")
    for t, k, old, new in PLANTS:
        s = [step(t), c]; assert s[k].count(old) == 1, old; s[k] = s[k].replace(old, new); build(t, lib(t) + s[0], s[1], "planted"); bad, _ = one(t, "planted", N); bad = bad and (k == 1 or claim(t, s[0], N // 5)); print(("found   " if bad else "MISSED  ") + f"{t}: `{old.strip()}` -> `{new.strip()}`", flush=True); fails += not bad
    print("all good" if not fails else f"{fails} FAILED"); sys.exit(fails > 0)
