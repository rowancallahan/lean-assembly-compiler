#!/usr/bin/env python3
"""xform.py OUTDIR SEED: Lean-semantics-preserving rewrites (at all sites, and at one random site) of programs nano accepts;
reports, per rewrite class, how many variants nano rejects although Lean accepts them. UNPROVEN glue. Needs nanorun, lean on PATH."""
import os, re, random, subprocess, sys, json, glob
from concurrent.futures import ThreadPoolExecutor
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
OUT, SEED = sys.argv[1], int(sys.argv[2]); os.makedirs(OUT, exist_ok=True); rng = random.Random(SEED)
NR = os.environ.get("NANORUN", "nanorun"); B2 = f"{R}/Testing/nano/v2self/B2.bin"
PRE = open(f"{R}/Nano/Main/Prelude.lean").read()
def nano(src, tag):
    open(f"{OUT}/{tag}.src", "w").write(src)
    subprocess.run([NR, B2, f"{OUT}/{tag}.src", f"{OUT}/{tag}.bin"], capture_output=True, timeout=900)
    return os.path.getsize(f"{OUT}/{tag}.bin") > 0
def lean(src, tag):
    open(f"{OUT}/{tag}_l.lean", "w").write(PRE + "\n" + src)
    p = subprocess.run(["lean", f"{OUT}/{tag}_l.lean"], capture_output=True, text=True, timeout=900)
    return "error" not in p.stdout + p.stderr
KW = {"def", "let", "if", "then", "else", "rd", "len", "put", "len'", "bnew", "bsize", "bget", "bset", "bpush", "Nat", "List", "UInt8", "UInt64", "Buf", "match", "with", "fun"}
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_']*|\d+|:=|=>|&&&|\|\|\||\^\^\^|<<<|>>>|==|→|.", re.S)
def toks(s): return TOK.findall(s)
isid = lambda t: re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", t) and t not in KW
isnum = lambda t: t.isdigit()
def sites(ts, kind):
    """indices of rewrite sites in token list ts"""
    out = []
    # RHS region = after `=>` or `:=` until the end of the def (line without leading space); binder names: after `let`
    inrhs = False; prevsig = None
    for k, t in enumerate(ts):
        if t in (":=", "=>"): inrhs = True
        if t == "def": inrhs = False
        if t.isspace() : continue
        ok_ctx = inrhs and prevsig not in ("let", "def", "|", ",")
        if kind == "paren_atom" and ok_ctx and (isid(t) or isnum(t)) and prevsig not in ("n",) : out.append(k)
        elif kind in ("hex", "ascr", "underscore", "leading0") and inrhs and isnum(t): out.append(k)
        elif kind == "nl_then" and t in ("then", "else"): out.append(k)
        elif kind == "let_nl" and t == ";": out.append(k)
        elif kind == "paren_if" and t == "(" and k + 2 < len(ts) and ts[k+1] == "if" : out.append(k)
        elif kind == "paren_rhs" and t in (":=", "=>"): out.append(k)
        elif kind == "tight_op" and t in ("+", "-", "*", "&&&", "|||", "<<<", ">>>", "==", "<", "/", "%"): out.append(k)
        elif kind == "gt" and t == "<": out.append(k)
        elif kind == "ne_cmp" and t == "==": out.append(k)
        elif kind == "ife_paren_cond" and t == "if": out.append(k)
        elif kind == "dblspace" and False: pass
        prevsig = t
    return out
def apply(ts, kind, k):
    ts = list(ts); t = ts[k]
    if kind == "paren_atom": ts[k] = f"({t})"
    elif kind == "hex": ts[k] = hex(int(t))
    elif kind == "leading0": ts[k] = "0" + t
    elif kind == "ascr": ts[k] = f"({t} : UInt64)"
    elif kind == "underscore": ts[k] = t if len(t) < 4 else t[:-3] + "_" + t[-3:]
    elif kind == "nl_then": ts[k] = "\n    " + t
    elif kind == "let_nl": ts[k] = "\n    "          # `let v := e; body` -> newline (same indentation of body)
    elif kind == "paren_if":                         # drop the paren: `op (if..)` -> `op if ..)`: handled by rhs closing below
        j = k + 1; d = 1
        while d: 
            if ts[j] == "(": d += 1
            elif ts[j] == ")": d -= 1
            j += 1
        ts[j-1] = ""; ts[k] = ""                      # `op (if ..)` -> `op if ..`
    elif kind == "paren_rhs":
        j = k + 1; d = 0
        while j < len(ts):                            # end of this rhs: next top-level `def`/`|` at line start
            if ts[j] in ("def",) : break
            if ts[j] == "|" and ts[j-1].endswith("\n") : break
            j += 1
        while ts[j-1].isspace(): j -= 1
        ts[k] = t + " ("; ts.insert(j, ")")
    elif kind == "tight_op": ts[k] = t
    elif kind == "gt": ts[k] = "<"
    return ts
def rename(s, how):
    ts = toks(s); m = {}
    for t in set(ts):
        if isid(t) and t != "m": m[t] = (t + "a") if how == "suffix" else ("v_" + t) if how == "prefix" else t.upper() if how == "upper" else t
    return "".join(m.get(t, t) for t in ts)
def spacing(s, how):
    if how == "tight": return re.sub(r" ?(\+|\*|&&&|\|\|\||<<<|>>>|==) ?", r"\1", s)
    if how == "blank": return s.replace("\ndef ", "\n\n\ndef ")
    if how == "indent4": return re.sub(r"\n  ", "\n    ", s)
    if how == "indent1": return re.sub(r"\n  ", "\n ", s)
    if how == "trail": return "\n".join(l + "  " for l in s.split("\n"))
    if how == "crlf": return s.replace("\n", "\r\n")
    if how == "nofinalnl": return s.rstrip("\n")
    if how == "doublenl": return s + "\n\n"
    if how == "rhs_nl": return s.replace(":=", ":=\n   ", 1) if False else re.sub(r":= ", ":=\n  ", s)
    if how == "comment": return s.replace("\n", " -- c\n") if False else re.sub(r"^(def .*)$", r"-- c\n\1", s, flags=re.M)
    if how == "comment_eol": return re.sub(r"\n", " -- c\n", s)
    return s
corpus = []
for f in sorted(glob.glob(f"{R}/Testing/nano/v2self/examples/*.lean")):
    corpus.append((os.path.basename(f), "".join(l for l in open(f) if not l.startswith("--"))))
G = f"{R}/Testing/nano/v2self/fuzz/nanogen.py"
subprocess.run([sys.executable, G, str(SEED), "30", f"{OUT}/gen"], capture_output=True)
for f in sorted(glob.glob(f"{OUT}/gen/*.src")): corpus.append(("gen_" + os.path.basename(f), open(f).read()))
base = {n: nano(s, "base_" + n) for n, s in corpus}
corpus = [(n, s) for n, s in corpus if base[n]]
big = open(f"{R}/Testing/nano/v2self/self_S_input.txt").read()
print("corpus accepted:", len(corpus), "+ self_S", file=sys.stderr)
jobs = []
KINDS = ["paren_atom", "hex", "leading0", "ascr", "underscore", "nl_then", "let_nl", "paren_if", "paren_rhs", "gt"]
def rewrite(ts, kind, ks):
    for k in sorted(ks, reverse=True): ts = apply(ts, kind, k)
    return "".join(ts)
for n, s in corpus:
    ts = toks(s)
    for kd in KINDS:
        ss = sites(ts, kd)
        if not ss: continue
        jobs.append((n, kd, "all", rewrite(ts, kd, ss)))
        for r in range(3): jobs.append((n, kd, "one", rewrite(ts, kd, [rng.choice(ss)])))
    for how in ["suffix", "prefix", "upper"]: jobs.append((n, "rename_" + how, "all", rename(s, how)))
    for how in ["tight", "blank", "indent4", "indent1", "trail", "crlf", "nofinalnl", "doublenl", "rhs_nl", "comment", "comment_eol"]: jobs.append((n, "space_" + how, "all", spacing(s, how)))
def run(a):
    i, (n, kd, mode, src) = a; t = f"v{i}"
    ok = nano(src, t)
    l = lean(src, t) if not ok else None
    return (n, kd, mode, ok, l, i)
with ThreadPoolExecutor(4) as ex: res = list(ex.map(run, enumerate(jobs)))
json.dump(res, open(f"{OUT}/xres.json", "w"))
from collections import Counter
C = Counter()
for n, kd, mode, ok, l, i in res: C[(kd, mode, "acc" if ok else ("REJ_leanok" if l else "REJ_leanerr"))] += 1
for k in sorted(C): print(*k, C[k])
