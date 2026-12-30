#!/usr/bin/env python3
"""both.py: programs through nano (its rules: CHECK = numrule/check.lean as a program; or a binary) and through Lean.  UNPROVEN test glue.
nano(CHECK, W, texts), lean(W, texts): per text None (refused, by ownership too) or the outputs on INP, as text.  both.py CHECK W cases.txt [-v]: the hand-made cases."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../..")
INP = [[], [7], [200, 100, 1], [0, 255, 10, 10, 65, 3, 128]]
P = open(R + "/Nano/Main/Prelude.lean").read(); P = "set_option linter.all false\n" + P[P.index("def rd"):]
def nano(chk, W, T):
    os.makedirs(W, exist_ok=True)
    for i, t in enumerate(T): open(f"{W}/{i}.lean", "w").write(t)
    open(W + "/list", "w").write("".join(f"{W}/{i}.lean\n" for i in range(len(T)))); open(W + "/inp", "w").write("".join(" ".join(map(str, a)) + "\n" for a in INP))
    o = subprocess.run([chk, W + "/list", W + "/inp", "own"], capture_output=True, text=True, check=True).stdout.splitlines(); assert len(o) == len(T), (len(o), len(T))
    return [(l.split(" = ")[1] if " ok" in l.split(" = ")[0] else None, l.split(" ", 1)[1][:60]) for l in o]
def lean1(W, k, T):
    s = P; line = s.count("\n"); start = []
    for i, t in enumerate(T):
        b = f"namespace T_{i}\n{t}\nend T_{i}\n" + f"#eval (\"V{i}=\" ++ \";\".intercalate (({INP} : List (List UInt8)).map fun a => \" \".intercalate ((T_{i}.m a).map fun b => toString b.toNat)))\n"
        start.append(line); s += b; line += b.count("\n")
    f = f"{W}/lean{k}.lean"; open(f, "w").write(s)
    return f, start
def lean(W, T, n=150):
    os.makedirs(W, exist_ok=True); J = [(a, lean1(W, a, T[a:a + n])) for a in range(0, len(T), n)]; V = [None] * len(T); E = [""] * len(T)
    for g in range(0, len(J), 3):
        ps = [(a, f, st, subprocess.Popen(["lean", "-DmaxErrors=1000000", f], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)) for a, (f, st) in J[g:g + 3]]
        for a, f, st, p in ps:
            o = p.communicate()[0]; bad = set()
            for m in re.finditer(r"^\S*lean\d+\.lean:(\d+):\d+: error[^:]*: (.*)", o, re.M):
                i = max(k for k, s in enumerate(st) if s < int(m.group(1))); bad.add(i); E[a + i] = E[a + i] or m.group(2)
            for m in re.finditer(r'"V(\d+)=([^"]*)"', o): V[a + int(m.group(1))] = m.group(2)
            for i in range(len(st)):
                if i in bad: V[a + i] = None
                else: assert V[a + i] is not None, (f, i, o[-500:])
    return list(zip(V, E))
def text(p):
    return p.replace("@", "\n") + "\n"
def cases(f):
    L = [l.rstrip("\n").split("|", 1) for l in open(f) if l.strip() and l[0] != "#"]
    T = [text(p) for _, p in L]; one = re.compile(r"def f( \(\w+ : List UInt8\) :| : List UInt8 (→|->)) UInt64\s")   # m calls such an f
    return L, [t if "def m " in t else t + "def m (x : List UInt8) : List UInt8 := put [] " + ("(f x)" if one.search(t) else "1") + "\n" for t in T]
if __name__ == "__main__":
    chk, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); L, T = cases(sys.argv[3])
    A, B = nano(chk, W, T), lean(W, T); bad = 0
    for (n, p), (a, w), (b, e) in zip(L, A, B):
        s = "BAD " if a is not None and a != b else "gap " if a is None and b is not None else "    "; bad += s == "BAD "
        if "-v" in sys.argv or s == "BAD ": print(s, f"{n:15} nano {'ok' if a is not None else w[:40]:28} Lean {'ok' if b is not None else 'REFUSES ' + e[:50]}")
    print(f"cases: {len(L)}, Lean accepts {sum(b is not None for b, _ in B)}, nano {sum(a is not None for a, _ in A)}, bad {bad}"); sys.exit(1 if bad else 0)
