"""both.py : run(CHECK, DIR, programs) -> per program (Lean's outputs or None, nano's verdict).  Every program has its own `m`; Lean gets each in its own namespace.  Test glue."""
import collections, os, re, shutil, subprocess
from multiprocessing import Pool
PRE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../Nano/Main/Prelude.lean")).read()
IN = [(0, 0), (1, 200), (3, 1), (8, 5)]; B = 250
def lean(name, body):
    open(name, "w").write(body); r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", name], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr; return r.stdout
def ns(i, t): return f"namespace N{i}\n{t}\nexample : _root_.List _root_.UInt8 → _root_.List _root_.UInt8 := m\nend N{i}\n"   # a program has an `m`
def job(z):
    CH, D, k0, T = z; f = f"{D}/{k0}"; H = PRE + "\n"; at = []; body = ""; line = H.count("\n") + 1
    for i, t in enumerate(T):
        s = ns(i, t); body += s; at += [i] * s.count("\n")
        open(f"{D}/p{k0 + i}", "w").write(t)
    out = lean(f + ".lean", H + body); er = [int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", out)]; assert all(e >= line for e in er), out[:500]
    # an error in the last token of a program can be reported in the next one: a program next to a bad one is run alone
    bad = {at[min(e - line, len(at) - 1)] for e in er}; sure = {}
    for i in sorted({j for b in bad for j in (b - 1, b, b + 1) if 0 <= j < len(T)}): sure[i] = "error" in lean(f"{f}s.lean", H + ns(i, T[i]))
    ok = [i for i in range(len(T)) if not sure.get(i, False)]
    L = {}
    for i, v in re.findall(r"^V (\d+) (.*)$", lean(f + "v.lean", H + "".join(ns(i, T[i]) for i in ok) + "".join(f'#eval IO.println s!"V {i} ' + ";".join(f"{{N{i}.m [{a}, {b}]}}" for a, b in IN) + '"\n' for i in ok)), re.M): L[int(i)] = re.sub(r"[\[\],]", "", v)
    assert set(L) == set(ok), (set(ok) - set(L))
    open(f + ".list", "w").write("".join(f"{D}/p{k0 + i}\n" for i in range(len(T)))); open(f + ".ins", "w").write("".join(f"{a} {b}\n" for a, b in IN))
    r = [l.split(" ", 1)[1].strip() for l in subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(r) == len(T)
    return [(L.get(i), r[i]) for i in range(len(T))]
def run(CH, D, P):
    os.makedirs(D, exist_ok=True)
    with Pool(4) as pool: return [x for l in pool.map(job, [(CH, D, k, P[k:k + B]) for k in range(0, len(P), B)], chunksize=1) for x in l]
def plant(O, R, n, exe, f, a, b):
    """planted mistake n: a copy of nano (O/plant_n) with one change, and `exe` built from it; O/exe is the lake package of the unchanged one"""
    D = f"{O}/plant_{n}"; shutil.rmtree(D, ignore_errors=True); os.makedirs(D + "/pkg"); subprocess.run(["cp", "-r", R + "/Nano", R + "/Spec", D], check=True); subprocess.run(["cp", "-r", f"{O}/{exe}/.lake", R + "/lean-toolchain", D + "/pkg"], check=True)
    p = f"{D}/Nano/Lexer/{f}.lean"; t = open(p).read(); assert t.count(a) == 1, (n, t.count(a), "the planted mistake no longer fits"); open(p, "w").write(t.replace(a, b))
    t = open(f"{O}/{exe}/lakefile.toml").read(); assert f'srcDir = "{R}"' in t; open(D + "/pkg/lakefile.toml", "w").write(t.replace(f'srcDir = "{R}"', f'srcDir = "{D}"'))
    r = subprocess.run(["lake", "build", exe], cwd=D + "/pkg", capture_output=True, text=True); assert r.returncode == 0, (n, r.stdout[-1500:]); return D, f"{D}/pkg/.lake/build/bin/{exe}"
def report(T, R):
    """prints the totals; the wrong accepts and the wrong values"""
    acc = [(i, l, v[5:]) for i, (l, v) in enumerate(R) if v.startswith("ok")]; assert not any("DIFFERS" in v for _, v in R)
    W = [i for i, l, _ in acc if l is None]; X = [i for i, l, v in acc if l is not None and l != v]
    print(f"{len(R)} programs; Lean accepts {sum(l is not None for l, _ in R)}; nano accepts {len(acc)}; wrong accepts {len(W)}; wrong values {len(X)}; valid ones refused {dict(collections.Counter(v for l, v in R if l is not None and not v.startswith('ok')))}")
    for S in (W, X):
        for i in S[:6]: print("  BAD", T[i].strip().replace("\n", " ⏎ ")[-700:], R[i])
    return W, X
