#!/usr/bin/env python3
"""asc_fuzz.py DIR SEED N : random programs with type-ascribed lets (FE_ASCRIBE.md) vs REAL Lean.
Each program is a chain of lets (plain or `let v : T := E ;`, T mostly UInt64) over random values (numerals, typed
words, shifts, ifs, nested lets, sometimes a Buf or a list: ill-typed on purpose) and a `put` result.  Lean elaborates
it (Prelude inlined, `#eval m` on a fixed input); B2 (RISC-V) and GA_arm (native A64) compile and run it under qemu.
FAIL (exit 1): nano accepts a text Lean rejects (GAP), nano's output differs from Lean's (MEANING), the two compilers
disagree, or the code of the text differs from the code of its rewrite `let v := E ||| 0 ;` (done here in Python, as
DsSpec.asc does it).  A GAP that the rewritten text has too is nano's, not the ascription's: it is printed as a "base
gap" and not counted (FE_ASCRIBE.md, "Found on the way").  Lean-valid texts nano rejects are counted as narrow (allowed).  The run must accept at least N // 10 programs
with an ascribed let (else the generator tests nothing).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm.
UNPROVEN test glue."""
import os, random, re, subprocess, sys, tempfile
from multiprocessing import Pool

D, SEED, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INP = bytes([7, 200, 3, 0, 255])
OPS = ["+", "-", "*", "&&&", "|||", "^^^", "/", "%"]
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
PRE = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
LEAN = os.path.expanduser("~/.elan/bin/lean")


def atom(r, env):
    k = r.random()
    ws = [n for n, t in env if t == "w"]
    if k < 0.30 and ws: return r.choice(ws)
    if k < 0.55: return str(r.choice([0, 1, 2, 3, 7, 255, 256, 1000, 18446744073709551615]))
    if k < 0.985: return f"( rd x {r.randrange(5)} )"
    bs = [n for n, t in env if t != "w"]
    if bs and k < 0.993: return r.choice(bs)
    return r.choice(["bnew", "[ ]"])


def expr(r, env, d):
    k = r.random()
    if d <= 0 or k < 0.25: return atom(r, env)
    if k < 0.55: return " ".join([atom(r, env)] + [f"{r.choice(OPS)} {atom(r, env)}" for _ in range(r.randint(1, 3))])
    if k < 0.65: return f"{atom(r, env)} {r.choice(['<<<', '>>>'])} {r.randrange(64)}"
    if k < 0.75: return f"( {expr(r, env, d - 1)} ) {r.choice(OPS)} {atom(r, env)}"
    if k < 0.88:
        return (f"if {atom(r, env)} {r.choice(['==', '<'])} {atom(r, env)} then {expr(r, env, d - 1)} "
                f"else {expr(r, env, d - 1)}")
    v = f"w{r.randrange(1000)}"
    s = f"let {v}{asc(r)} := {expr(r, env, d - 1)} ; {expr(r, env + [(v, 'w')], d - 1)}"
    return s if r.random() < 0.5 else f"( {s} )"


def asc(r):
    k = r.random()
    if k < 0.65: return " : UInt64"
    if k < 0.97: return ""
    return " : " + r.choice(["Nat", "UInt8", "Buf", "List UInt8", "( UInt64 )"])


def program(r):
    env, out = [], []
    for i in range(r.randint(1, 4)):
        v = f"v{i}"
        if r.random() < 0.04:
            out.append(f"let {v}{asc(r)} := {r.choice(['bnew', 'put [ ] 1'])} ;"); env.append((v, "b"))
        else:
            out.append(f"let {v}{asc(r)} := {expr(r, env, 2)} ;"); env.append((v, "w"))
    res = f"put ( put [ ] ( {expr(r, env, 1)} ) ) {atom(r, env)}"
    return "def m ( x : List UInt8 ) : List UInt8 :=\n  " + "\n  ".join(out + [res]) + "\n"


def rewrite(src):
    """the reference rewrite on space-separated tokens, as DsSpec.asc: `let v : UInt64 := E ;` -> `let v := E ||| 0 ;`"""
    out, st, ts, i = [], [], src.replace("\n", " \n ").split(" "), 0
    while i < len(ts):
        t = ts[i]
        if t == "let":
            a = ts[i + 2:i + 5] == [":", "UInt64", ":="] and re.fullmatch(r"[a-z][a-z0-9]*", ts[i + 1]) is not None
            st.append(a); out.append(t)
            if a: out += [ts[i + 1], ":="]; i += 4
        elif t == ";":
            if st and st.pop(): out += ["|||", "0"]
            out.append(t)
        else: out.append(t)
        i += 1
    return " ".join(out).replace(" \n ", "\n")


def lean(tag, src):
    open(f"{T}/{tag}.lean", "w").write(PRE + f"\nnamespace P\n{src}\n#eval (m {list(INP)}).map (·.toNat)\nend P\n")
    out = subprocess.run([LEAN, f"{T}/{tag}.lean"], capture_output=True, text=True)
    L = "REJ" if "error" in out.stdout + out.stderr else "ok"
    lv = re.findall(r"\[[0-9, ]*\]", out.stdout)
    return L, (lv[-1].replace(" ", "") if (L == "ok" and lv) else None)


def comp(tag, q, sh, c, src):
    return subprocess.run(q + [f"{D}/{sh}", f"{D}/{c}"], input=src.encode(), capture_output=True).stdout


def case(i):
    src = program(random.Random(SEED * 100003 + i))
    ref = rewrite(src)
    L, lv = lean(f"p{i}", src)
    n, same = {}, True
    for tag, q, sh, c in TARGETS:
        code = comp(tag, q, sh, c, src)
        same = same and code == comp(tag, q, sh, c, ref)   # the ascribed text and its rewrite are ONE program
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        o = subprocess.run(q + [f"{D}/{sh}", f"{T}/c{i}.{tag}"], input=INP, capture_output=True).stdout
        n[tag] = "[" + ",".join(str(b) for b in o) + "]"
    # a GAP that the rewritten text (no ascription) has too is not the ascription's: Lean's verdict on it decides
    base = L == "REJ" and n["rv"] is not None and lean(f"q{i}", ref)[0] == "REJ"
    return i, src, L, lv, n, same, base


if __name__ == "__main__":
    fails = narrow = acc = basegap = 0
    with Pool(int(os.environ.get("JOBS", "4"))) as p:
        for i, src, L, lv, n, same, base in p.imap(case, range(N)):
            Nn = "REJ" if n["rv"] is None else "ok"
            bad = ""
            if (n["rv"] is None) != (n["arm"] is None): bad = f"the compilers disagree: {n}"
            elif not same: bad = "the code differs from the code of the rewritten text"
            elif base: basegap += 1; print(f"base gap (not from the ascription: Lean rejects the rewritten text too), case {i}:\n{src}")
            elif L == "REJ" and Nn == "ok": bad = "GAP (nano accepts, Lean rejects)"
            elif L == "ok" and Nn == "ok" and not (n["rv"] == lv and n["arm"] == lv): bad = f"MEANING lean={lv} nano={n}"
            elif L == "ok" and Nn == "REJ": narrow += 1
            if Nn == "ok" and ": UInt64 :=" in src: acc += 1
            if bad: fails += 1; print(f"*** case {i}: {bad}\n{src}")
    print(f"asc_fuzz: {N} programs (seed {SEED}), {acc} accepted with an ascribed let, {narrow} narrow, "
          f"{basegap} base gaps (reported, not counted), {fails} FAIL")
    assert acc >= N // 10, "too few accepted programs with an ascribed let"
    sys.exit(1 if fails else 0)
