#!/usr/bin/env python3
"""test_registry.py [--list] : every test script under Testing/ runs in a gate step, or Testing/scripts/not_in_gate.txt says why not.
A file counts as run if main_checks.sh names it, directly or through a script it runs (names are searched in the text without comments, so this
is a check against forgetting, not a proof that the file runs).  Files looked at: *.sh, *.py, *.lean with a `main : IO`, `#eval` or `#guard`, and
expected*/baseline*/SHA256SUMS files; not Testing/**/archive/ and the program folders in CORPUS.
Exit 1: a file in no step and not listed; a listed file that is gone or is now run by a step; a line without a reason.
--list prints FILE and its step(s) (or its reason).  Testing/notes/TEST_AUDIT.md"""
import os, re, subprocess, sys
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
GATE, LIST = "Testing/scripts/main_checks.sh", "Testing/scripts/not_in_gate.txt"
CORPUS = re.compile(r"/(archive|probeset|probes|listparam|align|kernels|cleanstop|examples|examples_syntax|edge|edge_blt|edge_j|alias|v2f|X86K)/[^/]*\.lean$|/(archive|probes|natural)/|/probeset/.*\.lean$")
fs = [f for f in subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "Testing"], capture_output=True, text=True, check=True).stdout.splitlines() if os.path.exists(f)]
text = {f: open(f, errors="replace").read() for f in fs if re.search(r"\.(sh|py|lean)$", f)}
def is_test(f):
    if CORPUS.search(f): return False
    b = os.path.basename(f)
    if f.endswith(".lean"): return bool(re.search(r"^(#eval|#guard|(unsafe |partial )*def main\b.*\bIO\b)", text[f], re.M))
    return bool(re.search(r"\.(sh|py)$", b) or re.match(r"(expected|baseline).*|.*_baseline\.txt$|SHA256SUMS$", b))
def code(f, s):
    """the text without comments and without a Python file's docstring"""
    if f.endswith(".py"): s = re.sub(r'\A((#.*)?\n)*("""|\'\'\')[\s\S]*?\3', "", s)
    return "\n".join(re.sub(r"(^|\s)#( |!).*", "", l) for l in s.split("\n"))
named = {}
for f in fs: named.setdefault(os.path.basename(f), []).append(f)
def tail(a, b): return next((k for k, (x, y) in enumerate(zip(a[::-1], b[::-1])) if x != y), min(len(a), len(b)))   # equal components at the end
def refs(f, s):
    """the files that text s of file f names; of several files with one name, those that agree with the longest path, else the one in f's folder"""
    s = code(f, s); w = set(re.findall(r"[\w.-]+(?:/[\w.-]+)*", s)); out = set()
    if f.endswith(".py"): w |= {m + ".py" for l in re.findall(r"^\s*(?:import|from)\s+(.*)", s, re.M) for m in re.findall(r"\w+", l)}
    for x in w:
        c = [(tail(g.split("/"), x.split("/")), g) for g in named.get(x.split("/")[-1], ()) if g != f]
        if c and len(named[x.split("/")[-1]]) > 1:
            m = max(c)[0]; c = [t for t in c if t[0] == m] if m > 1 else [t for t in c if os.path.dirname(t[1]) == os.path.dirname(f)]
        out |= {g for _, g in c}
    return out
gate = code(GATE, text[GATE]); step = {}
one = r"^(\w+)\(\) \{(.*)\}\s*$"   # a function on one line; the others end at a line `}`
funcs = dict(re.findall(one, gate, re.M)); funcs.update(re.findall(r"^(\w+)\(\) \{(.*?)^\}", re.sub(one, "", gate, flags=re.M), re.M | re.S))
steps = re.findall(r"^(?:step|bg) (\w+) (\w+)", gate, re.M); assert len(steps) > 20
R = {f: refs(f, text[f]) for f in fs if re.search(r"\.(sh|py)$", f)}
REG = "Testing/scripts/regress.sh"; table = {k: re.search(rf"^{k}\(\) \{{.*?^\}}", text[REG], re.M | re.S)[0] for k in ("cheap", "slow")}   # its two test lists
for name, fn in steps:
    body = funcs[fn]
    q, seen = list(refs(GATE, body)), set()
    while q:
        f = q.pop()
        if f in seen or f == GATE: continue
        seen.add(f); step.setdefault(f, []).append(name)
        if f == REG: q += refs(REG, table["slow" if name == "regress_slow" else "cheap"])
        elif f != "Testing/scripts/test_registry.py": q += R.get(f, ())
step[GATE] = ["the gate"]
listed = {}; bad = []
for l in open(LIST):
    if l.startswith("#") or not l.strip(): continue
    p = [x.strip() for x in l.split("|")]
    if len(p) != 3 or p[1] not in ("tool", "delete", "part") or not p[2]: bad.append(f"{LIST}: want `FILE | tool, part or delete | reason`: {l.strip()}"); continue
    listed[p[0]] = p[1:]
tests = [f for f in fs if is_test(f)]
bad += [f"in no gate step: {f}   (add it to Testing/scripts/regress.sh or another step, or to {LIST} with a reason)" for f in tests if f not in step and f not in listed]
bad += [f"{LIST}: no such file: {f}" for f in listed if not os.path.exists(f)]
bad += [f"{LIST}: {f} is run by step {step[f][0]}: remove the line" for f in listed if f in step]
if "--list" in sys.argv:
    for f in tests: print(f, "|", ", ".join(step[f]) if f in step else ": ".join(listed.get(f, ["NONE", ""])))
for b in bad: print("FAIL", b)
print(f"test_registry: {len(tests)} test files; {sum(f in step for f in tests)} in a step, {len(listed)} listed as not in the gate, {len(bad)} problems")
sys.exit(1 if bad else 0)
