#!/usr/bin/env python3
"""harness.py: adapted from Testing/nano/enumnative/both.py, but with arbitrary-length/variable test
inputs (not fixed 2-byte pairs), so loop/Option programs that scan a whole byte stream (including a lone
\\r) can be tested on realistic inputs. Gives, per program: (Lean's answer via #eval, or None if Lean
refuses it) and nano's front-end verdict string from `check` (numrule). UNPROVEN test glue, round5 fuzz."""
import os, re, subprocess
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../../.."))
PRE = open(os.path.join(ROOT, "Nano/Main/Prelude.lean")).read()
B = 150  # programs per Lean invocation batch


def lst(vals):
    return "[" + ", ".join(str(v) for v in vals) + "]"


def lean(name, body):
    open(name, "w").write(body)
    r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", name], capture_output=True, text=True)
    assert r.returncode in (0, 1), r.stderr
    return r.stdout


def ns(i, t):
    return f"namespace N{i}\n{t}\nexample : _root_.List _root_.UInt8 -> _root_.List _root_.UInt8 := m\nend N{i}\n"


def job(z):
    CH, D, k0, T, INPUTS = z
    f = f"{D}/{k0}"
    H = PRE + "\n"
    at = []
    body = ""
    line = H.count("\n") + 1
    for i, t in enumerate(T):
        s = ns(i, t)
        body += s
        at += [i] * s.count("\n")
        open(f"{D}/p{k0 + i}", "w").write(t)
    out = lean(f + ".lean", H + body)
    er = [int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", out)]
    assert all(e >= line for e in er), out[:800]
    bad = {at[min(e - line, len(at) - 1)] for e in er}
    sure = {}
    for i in sorted({j for b in bad for j in (b - 1, b, b + 1) if 0 <= j < len(T)}):
        sure[i] = "error" in lean(f"{f}s.lean", H + ns(i, T[i]))
    ok = [i for i in range(len(T)) if not sure.get(i, False)]
    L = {}
    for i, v in re.findall(
        r"^V (\d+) (.*)$",
        lean(
            f + "v.lean",
            H
            + "".join(ns(i, T[i]) for i in ok)
            + "".join(
                f'#eval IO.println s!"V {i} '
                + ";".join("{N" + str(i) + ".m " + lst(inp) + "}" for inp in INPUTS)
                + '"\n'
                for i in ok
            ),
        ),
        re.M,
    ):
        L[int(i)] = re.sub(r"[\[\],]", "", v)
    assert set(L) == set(ok), (set(ok) - set(L))
    open(f + ".list", "w").write("".join(f"{D}/p{k0 + i}\n" for i in range(len(T))))
    open(f + ".ins", "w").write("".join(" ".join(map(str, inp)) + "\n" for inp in INPUTS))
    r = [
        l.split(" ", 1)[1].strip()
        for l in subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()
    ]
    assert len(r) == len(T)
    return [(L.get(i), r[i]) for i in range(len(T))]


def run(CH, D, P, INPUTS):
    """P: list of program texts (each own `m`). INPUTS: list of tuples of byte values (0..255),
    one test input per tuple, any length. Returns per program (Lean's ';'.join(' '.join(bytes)) or
    None, nano's check verdict string)."""
    os.makedirs(D, exist_ok=True)
    with Pool(4) as pool:
        return [
            x
            for l in pool.map(job, [(CH, D, k, P[k : k + B], INPUTS) for k in range(0, len(P), B)], chunksize=1)
            for x in l
        ]
