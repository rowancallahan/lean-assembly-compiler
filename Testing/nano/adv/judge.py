"""judge.py : nano (cur.x86, native) and Lean on a list of programs; used by lexgen.py.  UNPROVEN test glue.
nano sees every program alone; those it accepts go to Lean, many in one file, each in its own namespace; a program where the two disagree is asked again alone, so a neighbour cannot be the cause."""
import json, os, re, subprocess
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); W = os.environ.get("ADVW", H + "/w"); ENV = {**os.environ, "LEAN_PATH": H}; J = int(os.environ.get("J", 4))
INS = ["[]", "[0, 0]", "[1, 2, 3]", "[200, 7, 255, 0, 9]", "[5, 5, 5, 5, 5, 5]"]
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*|0x[0-9a-fA-F]+|[0-9][0-9_]*|\.[A-Za-z][A-Za-z0-9_']*|--[^\n]*|/-.*?-/|<\|>|>>>|<<<|&&&|\|\|\||\^\^\^|~~~|:=|=>|==|!=|&&|\|\||<\||\|>|->|<=|>=|\S", re.S)
def comp(t): r = subprocess.run([H + "/shim", H + "/cur.x86"], input=t.encode(), capture_output=True); assert r.returncode >= 0, (r.returncode, t); return r.stdout if r.returncode == 0 else b""
def value(c):
    o = []; f = f"{W}/v{os.getpid()}"; open(f + "c", "wb").write(c)
    for i in INS: open(f + "i", "wb").write(bytes(json.loads(i))); open(f + "o", "wb").close(); subprocess.run([H + "/nanorun", f + "c", f + "i", f + "o", "1024"], capture_output=True); o.append(list(open(f + "o", "rb").read()))
    return o
def nano(t): c = comp(t); return value(c) if c else None
def lean(f, s, sec): open(f, "w").write(s); return subprocess.run(["lean", "-DmaxErrors=1000000", f], capture_output=True, text=True, env=ENV, timeout=sec).stdout
def closed(t):
    """no block comment is open at the end (it would hide the programs behind it, without an error for them)"""
    d = i = 0
    while i < len(t):
        if t[i:i + 2] == "/-": d += 1; i += 2
        elif t[i:i + 2] == "-/" and d: d -= 1; i += 2
        elif t[i:i + 2] == "--" and not d: i = t.find("\n", i) if "\n" in t[i:] else len(t)
        else: i += 1
    return d == 0
def batch(a):
    """per program: None (Lean refuses it), its values, or `slow`"""
    k, T = a; O = [i for i, t in enumerate(T) if not closed(t)]
    if O and len(T) > 1:
        C = [i for i in range(len(T)) if i not in O]; R = [None] * len(T)
        for i, r in zip(C, batch((f"{k}c", [T[i] for i in C])) if C else []): R[i] = r
        for i in O: R[i] = batch((f"{k}o{i}", [T[i]]))[0]
        return R
    try: R = batch1(k, T)
    except subprocess.TimeoutExpired:
        if len(T) == 1: return ["slow"]
        h = len(T) // 2; return batch((k, T[:h])) + batch((f"{k}_{h}", T[h:]))
    q = [i for i, r in enumerate(R) if r == "?"]   # no error and no value: a neighbour's doing, or its own
    if q and len(T) == 1: return [None]
    for i in q: R[i] = batch((f"{k}q{i}", [T[i]]))[0]
    return R
def batch1(k, T):
    f = f"{W}/b{k}.lean"; P = "import Pre\nset_option linter.all false\n"; b = P; at = []; ln = P.count("\n"); sec = 10 + 0.15 * len(T)
    for i, t in enumerate(T): s = f"namespace N{i}\n{t}\nexample : _root_.List _root_.UInt8 → _root_.List _root_.UInt8 := m\nend N{i}\n"; b += s; at += [i] * s.count("\n")
    bad = {at[min(int(x) - 1 - ln, len(at) - 1)] for x in re.findall(r"\.lean:(\d+):\d+: error", lean(f, b, sec))}; g = [i for i in range(len(T)) if i not in bad]
    out = lean(f, P + "".join(f"namespace N{i}\n{T[i]}\nend N{i}\n" for i in g) + "".join(f'#eval IO.println s!"V {i} {{[{", ".join(INS)}].map N{i}.m}}"\n' for i in g), sec); V = {int(i): json.loads(v) for i, v in re.findall(r"^V (\d+) (.*)$", out, re.M)}
    return [V.get(i, "?") if i not in bad else None for i in range(len(T))]
def alone(t):
    try: o = lean(f"{W}/s{os.getpid()}.lean", f"import Pre\n{t}\n#eval [{', '.join(INS)}].map m\n", 60)
    except subprocess.TimeoutExpired: return "slow", ""
    if ": error" in o:   # perhaps only a limit of Lean (nesting 512, size 128 of the search for `Decidable`), no rule: ask again with higher ones
        try: o = subprocess.run(["lean", "--tstack=400000", "-DmaxRecDepth=100000", "-DsynthInstance.maxSize=100000", "-DsynthInstance.maxHeartbeats=0", "-DmaxHeartbeats=0", f"{W}/s{os.getpid()}.lean"], capture_output=True, text=True, env=ENV, timeout=60).stdout
        except subprocess.TimeoutExpired: return "slow", ""
    if ": error" in o: return None, o
    v = re.findall(r"^\[\[.*\]\]$", o.replace("\n ", " "), re.M); return (json.loads(v[-1]) if v else "?"), o
def judge(what, P, names=None, show=int(os.environ.get("SHOW", 12)), B=100):
    """P: programs, names: what was done to them.  Returns the number of wrong ones"""
    os.makedirs(W, exist_ok=True)
    with Pool(J) as p:
        N = p.map(nano, P, chunksize=20); I = [i for i, n in enumerate(N) if n is not None]; L = [x for l in p.imap(batch, [(k, [P[i] for i in I[k:k + B]]) for k in range(0, len(I), B)]) for x in l]
        slow = sum(l == "slow" for l in L); S = [i for i, l in zip(I, L) if l != N[i] and l != "slow"]; X = [(i, a) for i, a in zip(S, p.map(alone, [P[i] for i in S])) if a[0] != N[i] and a[0] != "slow"]
    print(f"{what}: {len(P)} programs, nano accepts {len(I)}, wrong {len(X)}" + (f", too slow in Lean {slow}" if slow else ""), flush=True)
    for i, a in X[:show]: print("  WRONG", "ACCEPT" if a[0] is None else "VALUE", names[i] if names else "", repr(P[i][-330:]), "nano", N[i][:3], "Lean", a[0] or re.findall(r"error[^\n]*", a[1])[:1])
    return len(X)
