#!/usr/bin/env python3
"""attack.py DIR IDEAS.py [IDEA ..] : programs written against the rules of structures, enums, `Bool` and `==`, by someone who wrote none of the rules (Testing/notes/ATTACK.md).
IDEAS.py defines `ideas()`: {idea: [(name, text)]}.  Every program is judged ALONE, at the ROOT namespace (enumnative/both.py puts programs into namespaces, which hides clashes with Lean's
root names), by real Lean (Prelude + text, `m` run on IN) and by every compiler binary BINS="name=file .." on nanorun.  A BAD line: accepted by a compiler and refused by Lean, or another value.
Exit 1 if there is one.  NOENUM=1: only programs without enums and `Bool` (for a compiler that has structures alone); ENUM=1: only the others; SAMPLE=n: every n-th program; ALL=1: a line per program.
nanorun: `cc -O2 Testing/nano/v2self/run/nanorun.c -o nanorun`.  UNPROVEN test glue."""
import collections, importlib.util, os, re, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(H + "/../../..")
PRE = open(ROOT + "/Nano/Main/Prelude.lean").read(); IN = [[], [1, 200], [3, 1], [8, 5], [255, 255, 7]]
W, F = os.path.abspath(sys.argv[1]), sys.argv[2]; RUN = os.environ["NANORUN"]; BINS = dict(b.split("=") for b in os.environ["BINS"].split())
def sh(a): return subprocess.run(a, capture_output=True, text=True, timeout=120)
def entry(t):
    """the full name of the text's `m`: the namespaces open at its `def m`"""
    st = []
    for l in t.split("\n"):
        w = l.split()
        if w[:1] == ["namespace"]: st.append(w[1])
        elif w == ["section"]: st.append("")
        elif w[:1] == ["end"]: st.pop()
        elif w[:2] == ["def", "m"]: return ".".join(["_root_"] + [x for x in st if x] + ["m"])
    return "m"
def lean(d, t):
    open(d + "/p.lean", "w").write(PRE + "\n" + t + "\n" + f"example : _root_.List _root_.UInt8 → _root_.List _root_.UInt8 := {entry(t)}\n" + "".join(f'#eval IO.println s!"V {{{entry(t)} {i}}}"\n' for i in IN))
    r = sh(["lean", "-Dlinter.all=false", d + "/p.lean"]); assert r.returncode in (0, 1), r.stderr
    e = [l for l in (r.stdout + r.stderr).split("\n") if ": error" in l]; v = [l[2:] for l in r.stdout.split("\n") if l.startswith("V ")]
    assert e or len(v) == len(IN), r.stdout[:800]
    return (None, e[0].split(": error", 1)[1][:160]) if e else (v, "")
def nano(d, b, t):
    open(d + "/p.src", "w").write(t); p = sh([RUN, BINS[b], d + "/p.src", d + f"/{b}.bin", "1900"]); assert "a0 =" in p.stderr, p.stderr
    if "a0 = 0 " not in p.stderr: return None
    o = []
    for i in IN:
        open(d + "/i", "wb").write(bytes(i)); q = sh([RUN, d + f"/{b}.bin", d + "/i", d + "/o"]); ok, empty = "a0 = 0 " in q.stderr, "a0 = 1 (ok, empty output)" in q.stderr
        v = list(open(d + "/o", "rb").read()) if ok or empty else None; assert not empty or v == [], (q.stderr, v)   # status 1: the output is the empty list, a value like any other
        o.append(q.stderr.strip()[:60] if v is None else str(v))
    return o
def job(z):
    k, (n, t) = z; d = f"{W}/{k}"; os.makedirs(d, exist_ok=True); l, e = lean(d, t); return n, l, e, {b: nano(d, b, t) for b in BINS}
if __name__ == "__main__":
    s = importlib.util.spec_from_file_location("ideas", F); M = importlib.util.module_from_spec(s); s.loader.exec_module(M); I = M.ideas(); bad = 0
    with Pool(4) as pool:
        for idea in sys.argv[3:] or I:
            P = list({t: (n, t) for n, t in I[idea]}.values())
            if os.environ.get("NOENUM"): P = [z for z in P if not re.search(r"\b(inductive|Bool|deriving|true|false)\b", z[1])]
            if os.environ.get("ENUM"): P = [z for z in P if re.search(r"\b(inductive|Bool|deriving|true|false)\b", z[1])]
            P = P[::int(os.environ.get("SAMPLE", 1))]
            if not P: print(f"{idea}: no program left"); continue
            R = pool.map(job, [(f"{idea}.{k}", p) for k, p in enumerate(P)], chunksize=2)
            c = collections.Counter(); out = []
            for (n, t), (_, l, e, v) in zip(P, R):
                c["Lean ok"] += l is not None
                for b, o in v.items():
                    c[b + " ok"] += o is not None
                    if o is not None and (l is None or o != l): bad += 1; c["BAD " + b] += 1; out.append(f"  BAD {b} [{n}] " + (f"WRONG ACCEPT, Lean{e}" if l is None else f"WRONG VALUE {o} Lean {l}"))
                if os.environ.get("ALL"): out.append(f"  {n}: Lean {'ok' if l else 'refuses' + e}; " + " ".join(f"{b}={'ok' if o else 'no'}" for b, o in v.items()))
            print(f"{idea}: {len(P)} programs; " + ", ".join(f"{k} {x}" for k, x in sorted(c.items())), flush=True); print("\n".join(out[:60]), flush=True) if out else None
    sys.exit(1 if bad else 0)
