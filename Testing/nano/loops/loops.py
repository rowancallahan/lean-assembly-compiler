#!/usr/bin/env python3
"""loops.py TRIAL PART [EVERY] : the trial rules for `do`, `let mut`, `for` (DoTrial.lean, compiled: TRIAL) against Lean.  Lean judges BOTH sides: what the rules rewrite Lean must take before and after,
with the same value for n = 0 .. 4 and two values of v (0 wrong).  A gap: Lean takes the program, the rules refuse it; counted by the reason they give.
small    ALL bodies of one or two statements from a list of 170 (assignments, `break`, `continue`, `return`, a hidden name, `if` with one or two statements, with `else`, an inner loop), in a loop and without one
rand     random programs, up to 3 loops deep, arrays, tuples, `unless`, `else if`; two thirds with a mistake: no `mut`, a hidden `mut`, `break` outside, a wrong column, a missing type or value, a word gone or twice
trap     single programs, each with the reason why it is there
With NANO=1 nano gets the rewritten programs too (those without arrays; `i.toUInt64`, which nano does not have yet, is a small def): each must be PROVED by the proof tool (Testing/trialexport, built):
nano's term of the rewritten text computes Lean's `m` of the same text, where `m` calls `f` with the length and the first byte.  With PROVE=1 Lean must PROVE for each program that it equals the rewritten one for all inputs (LoopsEq.lean); so PROVE and NANO together are a chain of proofs from the program with `for` to nano's term."""
import collections, itertools, json, os, random, re, subprocess, sys
from multiprocessing import Pool
W = os.environ.get("W", "/tmp/loops"); H = os.path.dirname(os.path.abspath(__file__)); TRIAL = ""
HEAD = "def f (n : Nat) (v : UInt64) (a : Array UInt64) : UInt64 := Id.run do\n"
def put(L, k): return "\n".join("  " * k + l for l in L)
S0 = [["x := x * 3 + i.toUInt64"], ["y := y + x"], ["break"], ["continue"], ["return x + 7"], ["let x := y"], ["let k := x + 1", "y := y + k"]]
CON = ["i % 2 == 1", "x > 4"]
def ifs(c, A, B=None): return [f"if {c} then"] + ["  " + l for l in A] + (["else"] + ["  " + l for l in B] if B else [])
S1 = S0 + [ifs(CON[k % 2], A) for k, A in enumerate(S0)] + [ifs(CON[k % 2], A, B) for k, (A, B) in enumerate(itertools.product(S0, S0))] + [ifs(CON[k % 2], A + B) for k, (A, B) in enumerate(itertools.product(S0, S0))] + [["for j in [0:i] do"] + ["  " + l.replace("i.to", "j.to") for l in A] for A in S0] + [["for j in [1:3] do"] + ["  " + l for l in A] + ["  " + l for l in ifs("j == 2", B)] for A, B in itertools.product(S0, S0)]
TOP = ["let mut x : UInt64 := v", "let mut y : UInt64 := 1"]
def prog(B, loop=True):
    return HEAD + put(TOP, 1) + "\n" + (put(["for i in [0:n] do"], 1) + "\n" + put(B, 2) if loop else put(["let i := n"], 1) + "\n" + put(B, 1)) + "\n" + put(["return x * 100 + y"], 1) + "\n"
def small():
    P = {}
    for A in S1:
        for l in (True, False): P.setdefault(prog(A, l), "one")
    for A, B in itertools.product(S1, S1): P.setdefault(prog(A + B), "two")
    for A, B in itertools.product(S1[:70], S1[:70]): P.setdefault(prog(A + B, False), "two, no loop")
    return P
class G:
    def __init__(s, r, bad): s.r, s.bad, s.k = r, bad, 0
    def e(s, env):
        r = s.r; w = [n for n, t, _ in env if t == "U"]; nat = [n for n, t, _ in env if t == "N"]; x = r.random()
        if x < .1 and nat: return r.choice(nat) + ".toUInt64"
        if x < .2: return f"a[{r.choice(nat)}]!" if nat else "v"
        if x < .3: return f"(if {s.c(env)} then {r.choice(w)} else {r.choice(w)})"
        if x < .5 or not w: return r.choice(w or ["v"])
        return f"{r.choice(w)} {r.choice(['+', '*', '-', '^^^', '%'])} {r.choice(w + ['3', '1', '2'])}"
    def c(s, env):
        r = s.r; w = [n for n, t, _ in env if t == "U"]; nat = [n for n, t, _ in env if t == "N"]
        if nat and r.random() < .5: return f"{r.choice(nat)} {r.choice(['==', '<', '>'])} {r.randint(0, 3)}" if r.random() < .6 else f"{r.choice(nat)} % 2 == {r.randint(0, 1)}"
        return f"{r.choice(w)} {r.choice(['<', '>', '==', '!='])} {r.choice(w + ['4', '10'])}"
    def bl(s, env, d, loop, n):
        """lines of a block; env: (name, U word | N Nat, mut)"""
        r = s.r; env = list(env); o = []
        for j in range(n):
            last = j == n - 1; x = r.random(); mu = [m for m, t, q in env if q and t == "U"]
            if s.bad and x < .015 and mu: o.append(f"let {r.choice(mu)} := {s.e(env)}"); continue
            if s.bad and x < .03: o.append(f"{r.choice([m for m, t, q in env if not q and t == 'U'] or ['zz'])} := {s.e(env)}"); continue
            if s.bad and x < .04: o.append(r.choice(["break", "continue", "return v"])); continue
            if last and loop and x < .3: o.append(r.choice(["break", "continue", "continue", "return " + s.e(env)])); continue
            if last and not loop and d < 3 and x < .15: o.append("return " + s.e(env)); continue
            if x < .5 and mu: o.append(f"{r.choice(mu)} := {s.e(env)}")
            elif x < .55 and len(mu) > 1: p = r.sample(mu, 2); o.append(f"({p[0]}, {p[1]}) := ({s.e(env)}, {s.e(env)})")
            elif x < .65: s.k += 1; q = r.random() < .5; nm = r.choice("pqst") + str(s.k); o.append(f"let {'mut ' if q else ''}{nm} : UInt64 := {s.e(env)}" if not (s.bad and r.random() < .1) else f"let {'mut ' if q else ''}{nm} := {s.e(env)}"); env.append((nm, "U", q))
            elif d <= 0: o.append(f"{r.choice(mu)} := {s.e(env)}" if mu else f"let _u := {s.e(env)}")
            elif x < .85:
                A = s.bl(env, d - 1, loop, r.randint(1, 3)); z = r.random()
                if z < .15: o += [f"unless {s.c(env)} do"] + ["  " + l for l in A]
                elif z < .3 and len(A) == 1 and not A[0].startswith(("if", "for", "unless", "let")): o.append(f"if {s.c(env)} then {A[0]}")
                else:
                    o += [f"if {s.c(env)} then"] + ["  " + l for l in A]
                    if r.random() < .3: o += [f"else if {s.c(env)} then"] + ["  " + l for l in s.bl(env, d - 1, loop, r.randint(1, 2))]
                    if r.random() < .5: o += ["else"] + ["  " + l for l in s.bl(env, d - 1, loop, r.randint(1, 3))]
            else:
                s.k += 1; i = r.choice("ij") + str(s.k); nat = [m for m, t, _ in env if t == "N"]
                if r.random() < .25: h, t = f"for {i} in a do", "U"
                else: h, t = f"for {i if r.random() < .8 else '_'} in [{r.choice(['0', '0', '1', '', r.choice(nat)])}:{r.choice(nat + ['3', 'a.size', r.choice(nat) + ' + 1'])}] do", "N"
                o += [h] + ["  " + l for l in s.bl(env + ([(i, t, False)] if "_" not in h[:6] else []), d - 1, True, r.randint(1, 4))]
        return o
def rand(n=60000):
    P = {}
    for j in range(n):
        r = random.Random(f"l{j}"); bad = r.random() < .6; g = G(r, bad); env = [("n", "N", False), ("v", "U", False), ("x", "U", True), ("y", "U", True)]
        L = TOP + g.bl(env, 3, False, r.randint(1, 5)) + ["return x * 100 + y"]; why = "bad" if bad else "good"
        if bad and r.random() < .5:
            k = r.randrange(len(L)); z = r.random()
            if z < .25: L[k] = " " + L[k]
            elif z < .4: L[k] = L[k][1:] if L[k][0] == " " else L[k]
            elif z < .6: w = L[k].split(" "); del w[r.randrange(len(w))]; L[k] = " ".join(w) or "x"
            elif z < .8: w = L[k].split(" "); q = r.randrange(len(w)); w.insert(q, r.choice(w + ["else", "do", "mut", "break", ";", "x", ":="])); L[k] = " ".join(w)
            elif z < .9: del L[k]
            else: L.insert(k, L[r.randrange(len(L))])
        P.setdefault(HEAD + put(L, 1) + "\n", why)
    return P
def trap():
    T = {"the bound changes in the loop": (["let mut m := n", "for i in [0:m] do", "  m := m + 1", "  x := x + i.toUInt64", "x := x + m.toUInt64"]), "the array changes in the loop": (["let mut b : Array UInt64 := a", "for i in b do", "  b := b.push i", "  x := x + i", "x := x + b.size.toUInt64"]),
     "the loop's name hides itself": (["for i in [0:n] do", "  let i := i + 1", "  x := x * 2 + i.toUInt64"]), "a name of a branch is not known behind it": (["let k : UInt64 := 5", "for i in [0:n] do", "  if i == 1 then", "    let k : UInt64 := 7", "    x := x + k", "    if x > 9 then break", "  x := x * 2 + k"]),
     "break in the inner loop only": (["for i in [0:n] do", "  for j in [0:4] do", "    if j == i then break", "    x := x + 1", "  y := y * 2"]), "return through two loops": (["for i in [0:n] do", "  for j in [0:4] do", "    if i * j == 6 then return i.toUInt64 * 10 + j.toUInt64", "    x := x + 1", "  y := y * 2"]),
     "backwards": (["for i in [3:n] do", "  x := x + i.toUInt64 + 1"]), "mut inside starts anew": (["for i in [0:n] do", "  let mut k : UInt64 := 0", "  for _ in [0:i] do", "    k := k + 1", "  x := x * 5 + k"]), "swap": (["for _ in [0:n] do", "  (x, y) := (y, x + y)"]),
     "nothing changes": (["for i in [0:n] do", "  let k := i + 1", "x := 3"]), "the value of the last line": (["for i in [0:n] do x := x + 1"]), "one line": (["for i in [0:n] do", "  if i == 1 then x := 5; y := 7", "  x := x + 1"]), "one line else": (["for i in [0:n] do", "  if i == 1 then x := 5 else y := y + x; x := x + 1"]),
     "a flag and a value": (["for i in [0:n] do", "  if i == 1 then", "    x := x + 1", "    if v == 3 then return x", "    if x > 9 then continue", "  else", "    y := y + 1", "    if y > 3 then break", "  x := x * 7"]), "a hidden immutable": (["let k : UInt64 := 3", "for i in [0:n] do", "  let k := k + i.toUInt64", "  x := x + k", "x := x + k"]),
     "a comment and an empty line": (["for i in [0:n] do", "  -- c", "", "  x := x + 1", "    -- d", "  y := y + 1"]), "an if value over lines": (["for i in [0:n] do", "  x := if i == 1 then", "      4", "    else", "      x + 1"]), "a step": (["for i in [0:n:2] do", "  x := x + 1"])}
    P = {}
    for k, L in T.items(): P[HEAD + put(TOP + L, 1) + "\n  return x * 100 + y\n"] = k
    P[HEAD + put(TOP + ["for i in [0:n] do x := x + 1", "x * 2 + y"], 1) + "\n"] = "without `return` at the end"; return P
def trial(a):
    k, T = a; d = f"{W}/t{os.getpid()}"; os.makedirs(d, exist_ok=True); F = []
    for i, t in enumerate(T): F.append(f"{d}/{i}"); open(F[-1], "w").write(t)
    o = subprocess.run([TRIAL, *F], capture_output=True, text=True); assert o.returncode == 0, o.stderr[-500:]; R = re.split(r"(?m)^=== .*\n", o.stdout)[1:]; assert len(R) == len(T); return R
EV = "#eval ((List.range 5).flatMap fun n => [0, 3].map fun v => ({0}.f n v #[5, 1, 7]).toNat)\n"
def lean(a):
    """per text: the values, or None"""
    k, T = a; f = f"{W}/l{os.getpid()}.lean"; s = "set_option linter.all false\nset_option maxRecDepth 4000\n"; st = []
    for i, t in enumerate(T): b = f"namespace Q{i}\n{t}\nend Q{i}\n#eval \"V{i}\"\n" + EV.format(f"Q{i}"); st.append(s.count("\n") + 1); s += b
    open(f, "w").write(s); o = subprocess.run(["lean", "-DmaxErrors=1000000", f], capture_output=True, text=True, timeout=1800).stdout; bad = set()
    for m in re.finditer(r"^\S*\.lean:(\d+):\d+: error", o, re.M): bad.add(max(i for i, x in enumerate(st) if x <= int(m[1])))
    V = dict((int(m[1]), json.loads(m[2])) for m in re.finditer(r'(?m)^"V(\d+)"\n(?:(?!"V|\[).*\n)*(\[[^\]]*\])', o)); R = [None if i in bad else V.get(i, "?") for i in range(len(T))]
    if len(T) == 1: return [None if R[0] == "?" else R[0]]
    R = [lean((k, [T[i]]))[0] if v == "?" else v for i, v in enumerate(R)]   # a mistake in front of it swallowed its value: alone
    return R
def prove(a):
    """per pair (program, rewritten): True, or the error"""
    k, P = a; f = f"{W}/p{os.getpid()}.lean"; s = "import LoopsEq\nset_option linter.all false\nset_option maxHeartbeats 2000000\n"; st = []
    for i, (t, r) in enumerate(P):
        st.append(s.count("\n") + 1); s += f"namespace U{i}\n{t}\nend U{i}\nnamespace N{i}\n{r}\nend N{i}\ntheorem ok{i} (n v a) : U{i}.f n v a = N{i}.f n v a := by unfold U{i}.f N{i}.f; loops_eq\n#print axioms ok{i}\n"
    open(f, "w").write(s); o = subprocess.run(["lean", "-M", "4000", "-DmaxErrors=1000000", f], capture_output=True, text=True, timeout=3600, env=dict(os.environ, LEAN_PATH=W)).stdout; E = {}
    for m in re.finditer(r"^\S*\.lean:(\d+):\d+: error(.*(?:\n(?!\S*\.lean:\d|'ok).*)*)", o, re.M): E.setdefault(max(i for i, x in enumerate(st) if x <= int(m[1])), m[2])
    A = {int(m[1]): m[2] for m in re.finditer(r"'ok(\d+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", o)}
    return [E.get(i) or (True if i in A and set(re.findall(r"[\w.]+", A[i].partition("[")[2])) <= {"propext", "Classical.choice", "Quot.sound"} else "axioms: " + str(A.get(i))) for i in range(len(P))]
WRAP = "def hq (k : Nat) : UInt64 := if k == 0 then 0 else if k == 1 then 1 else if k == 2 then 2 else if k == 3 then 3 else 4\n", "def m (x : List UInt8) : List UInt8 := let r := f (len' x) (rd x 0); put (put [] r) (r >>> 8)\n"
def nano(part, T, R):
    """what nano does with the rewritten texts: refused ones are counted by the reason"""
    sys.path.insert(0, H + "/../../trialexport"); import oracle
    I, n = [], 0
    for i, (t, r) in enumerate(zip(T, R)):
        r = r.replace(" (a : Array UInt64)", "")
        if re.search(r"Array|\ba\[|\ba\.size", r): n += 1; continue
        f = f"{W}/n{i}.lean"; open(f, "w").write(WRAP[0] + re.sub(r"\b(\w+)\.toUInt64", r"(hq \1)", r).lstrip("\n").rstrip() + "\n" + WRAP[1]); I.append((i, f, f))
    Q = oracle.check(I, jobs=int(os.environ.get("J", 3))); c = collections.Counter(q["verdict"] for q in Q); print(f"{part}, nano: {len(I)} rewritten programs ({n} with arrays left out), {dict(c)}")
    w = collections.Counter(q["verdict"] + ": " + re.sub(r"`[^`]*`", "`..`", q["detail"].split("\n")[0])[:150] for q in Q if q["verdict"] != "proved"); print("  ", *w.most_common(12), sep="\n   ") if w else None
    seen = set()
    for q in Q: q["id"] = int(q["id"])
    for q in sorted(Q, key=lambda q: len(T[q["id"]])):
        k = q["verdict"] + q["detail"][:40] + str(len(seen))
        if q["verdict"] != "proved" and k not in seen and len(seen) < int(os.environ.get("SHOW", 4)): seen.add(k); print("   NOT PROVED", q["verdict"], q["detail"][:400], "\n" + T[q["id"]] + "--- becomes\n" + open(f"{W}/n{q['id']}.lean").read())
    return len(I) - c["proved"]
if __name__ == "__main__":
    TRIAL = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); bad = 0
    for part in [sys.argv[2]] if sys.argv[2] != "all" else ["trap", "rand", "small"]:
        P = globals()[part](); T = list(P)[::int((sys.argv[3:] + ["1"])[0])]
        with Pool(int(os.environ.get("J", 3))) as p:
            R = [x for l in p.imap(trial, [(k, T[k:k + 50]) for k in range(0, len(T), 50)]) for x in l]; ok = [i for i, r in enumerate(R) if not r.startswith("REFUSED")]
            L = [x for l in p.imap(lean, [(k, T[k:k + 40]) for k in range(0, len(T), 40)]) for x in l]; N = dict(zip(ok, [x for l in p.imap(lean, [(k, [R[i] for i in ok[k:k + 40]]) for k in range(0, len(ok), 40)]) for x in l]))
        for i in [i for i in ok if L[i] != N[i]]: L[i], N[i] = lean((i, [T[i]]))[0], lean((i, [R[i]]))[0]   # a mistake of the program in front of it may have been counted for this one: alone
        X = [i for i in ok if L[i] != N[i]];   # both refused: a mistake inside an expression, which the later stages see; the rules keep its words
        both = sum(L[i] is None and N[i] is None for i in ok); gap = [i for i in range(len(T)) if i not in N and L[i] is not None]; bad += len(X)
        print(f"{part}: {len(T)} programs, Lean takes {sum(l is not None for l in L)}, the rules {len(ok) - both} (and {both} that Lean refuses before and after), WRONG {len(X)}, gaps {len(gap)}", flush=True)
        for i in X[:int(os.environ.get("SHOW", 4))]: print("  WRONG", P[T[i]], "| Lean:", "refuses the program" if L[i] is None else "refuses the rewritten one" if N[i] is None else f"{L[i]} and {N[i]}", "\n" + T[i] + "--- becomes\n" + R[i])
        print("  gaps:", collections.Counter(re.sub(r"`[^`]*`", "`..`", R[i].strip()) for i in gap).most_common(12)); [print("   GAP", R[i].strip(), "\n" + T[i]) for i in gap[:int(os.environ.get("GAPS", 2))]]
        if os.environ.get("PROVE"):
            for m in ("HiddenLoop", "LoopsEq"): subprocess.run(["lean", "-R", H, "-o", f"{W}/{m}.olean", f"{H}/{m}.lean"], check=True, env=dict(os.environ, LEAN_PATH=W), stdout=subprocess.DEVNULL)
            G_ = [i for i in ok if L[i] is not None and not re.search(r"for \w+ in [ab] do", T[i])]   # `for x in array`: no rule in LoopsEq.lean yet
            with Pool(int(os.environ.get("J", 3))) as p: Q = [x for l in p.imap(prove, [(k, [(T[i], R[i]) for i in G_[k:k + 20]]) for k in range(0, len(G_), 20)]) for x in l]
            X = [(i, q) for i, q in zip(G_, Q) if q is not True]; bad += len(X); print(f"{part}, proved equal for all inputs: {len(G_) - len(X)} of {len(G_)} ({sum(L[i] is not None for i in ok) - len(G_)} with `for x in array` left out)", flush=True)
            for i, q in sorted(X, key=lambda x: len(T[x[0]]))[:int(os.environ.get("SHOW", 4))]: print("   NOT PROVED EQUAL", str(q)[:1500], "\n" + T[i] + "--- becomes\n" + R[i])
        if os.environ.get("NANO"): G_ = [i for i in ok if L[i] is not None]; bad += nano(part, [T[i] for i in G_], [R[i] for i in G_])
    sys.exit(bad > 0)
