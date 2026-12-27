"""emut.py SEED N [plant] : random programs with two enums that share constructor names, and copies of them with one type or constructor exchanged for another.
nano accepts => Lean accepts, before and after lowering, with the values the machine code gives.  Nothing in the lowered text shows a mix-up of two enums (both are
numbers), so an error there would be silent.  `plant`: OUT was built from rules and code with such an error (eplant.sh): the test must find it.  Test glue."""
import collections, random, re, sys
import chk
E = {"C": ["a", "b", "c"], "D": ["b", "d", "a"]}
H = "inductive C where\n  | a | b | c\ninductive D where\n  | b | d | a\nstructure T where\n  c : C\n  d : D\n  x : UInt64\n"
def con(R, t, dot): x = R.choice(E[t]); return f".{x}" if dot and R.random() < .6 else f"{t}.{x}"
def arms(R, t, f):
    xs = R.sample(E[t], 3); k = R.randrange(4); d = lambda x: f"{t}.{x}" if R.random() < .5 else f".{x}"
    if k == 0: return " ".join(f"| {d(x)} => {f()}" for x in xs)
    if k == 1: return f"| {d(xs[0])} => {f()} | {d(xs[1])} => {f()} | _ => {f()}"
    if k == 2: return f"| {d(xs[0])} | {d(xs[1])} => {f()} | {d(xs[2])} => {f()}"
    return f"| {t}.{xs[0]} => {f()} | _ => {f()}"
def gen(R):
    V = [("c", "C"), ("d", "D"), ("s.c", "C"), ("s.d", "D")]
    def en(t, n, dot=True):   # an atom of type t
        k = R.randrange(7 if n else 3)
        if k < 2: return R.choice([v for v, u in V if u == t])
        if k == 2: return con(R, t, dot)
        if k == 3: return f"(f{t} {en('C', n-1)} {en('D', n-1)})"
        if k == 4: return f"(g{t} {num(n-1)})"
        if k == 5: return f"(if {num(n-1)} < b then {en(t, n-1, dot)} else {en(t, n-1, dot)})"
        return f"(h{t} {en('D' if t == 'C' else 'C', n-1)})"
    def num(n):
        k = R.randrange(5 if n else 2)
        if k < 2: return R.choice(["b", "s.x", "(b + 1)"])
        if k == 2: t = R.choice("CD"); return f"(n{t} {en(t, n-1)})"
        if k == 3: return f"(tt (T.mk {en('C', n-1)} {en('D', n-1)} {num(n-1)}))"
        return f"(tt {{ s with {R.choice(['c := ' + en('C', n-1), 'd := ' + en('D', n-1)])} }})"
    def mat(n, f):
        t = R.choice("CD"); return f"match {en(t, n, False)} with " + arms(R, t, f)
    o = H
    for t in "CD":
        o += f"def g{t} (a : UInt64) : {t} := if a < 2 then {con(R,t,1)} else if a < 5 then {con(R,t,1)} else {con(R,t,1)}\ndef n{t} (z : {t}) : UInt64 := match z with " + arms(R, t, lambda i=iter((10, 20, 30, 40)): next(i)) + "\n"
    o += f"def hC (z : D) : C := match z with " + arms(R, "D", lambda: con(R, "C", 1)) + "\ndef hD (z : C) : D := match z with " + arms(R, "C", lambda: con(R, "D", 1)) + "\n"
    o += "def fC (z : C) (w : D) : C := match w with " + arms(R, "D", lambda: R.choice(["z", con(R, "C", 1), "hC w"])) + "\ndef fD (z : C) (w : D) : D := match z with " + arms(R, "C", lambda: R.choice(["w", con(R, "D", 1), "hD z"])) + "\n"
    o += "def tt (t : T) : UInt64 := nC t.c * 100 + nD t.d + t.x\n"
    o += "def lo (n : Nat) (b : UInt64) (c : C) (s : T) : UInt64 :=\n  match n with\n  | 0 => tt s + nC c\n  | k + 1 => let d := s.d; lo k (b + 1) " + f"{en('C', 1)} {{ s with d := {en('D', 1)} }}\n"
    o += "def f (b : UInt64) (c : C) (d : D) (s : T) : UInt64 :="
    for i in range(R.randrange(4)):
        k = R.randrange(4); t = R.choice("CD")
        if k == 0: o += f"\n  let {t.lower()} := {en(t, 2, False)};"
        elif k == 1: o += f"\n  let {t.lower()} : {t} := {en(t, 2)};"
        elif k == 2: o += f"\n  let b : UInt64 := {mat(1, lambda: num(1))};"
        else: o += f"\n  let s : T := ⟨{en('C', 1)}, {en('D', 1)}, {num(1)}⟩;"
    o += "\n  " + (mat(2, lambda: num(1)) if R.random() < .7 else num(3))
    return o + "\ndef m (i : List UInt8) : List UInt8 := put (put [] (f (rd i 0) (gC (rd i 1)) (gD (rd i 2)) ⟨gC (rd i 0), .d, rd i 1⟩)) (lo 3 (rd i 1) C.b ⟨.a, D.a, 3⟩)\n"
P = re.compile(r"(?<![A-Za-z0-9_.'])(C|D)(?=[\s)])|(?<![A-Za-z0-9_'])(C|D)(?=\.)|\.(a|b|c|d)\b(?! :)|(?<=[ (])(c|d|s\.c|s\.d)(?=[ )])|\b(hC|hD|gC|gD|nC|nD)\b")
def mutate(R, s):
    L = [m for m in P.finditer(s) if m.start() > len(H)]; m = R.choice(L); w = m[0]
    if w in "CD": n = "D" if w == "C" else "C"
    elif w[0] == ".": n = "." + R.choice([x for x in "abcd" if x != w[1]])
    elif w in ("c", "d", "s.c", "s.d"): n = R.choice([x for x in ("c", "d", "s.c", "s.d") if x != w])
    else: n = w[0] + ("D" if w[1] == "C" else "C")
    return s[:m.start()] + n + s[m.end():]
if __name__ == "__main__":
    R = random.Random(int(sys.argv[1])); X = []
    for i in range(int(sys.argv[2])):
        s = gen(R); X += [(f"p{i}", s)] + [(f"q{i}_{j}", mutate(R, s)) for j in range(3)]
    if sys.argv[3:] == ["plant"]:
        try: chk.run(chk.S + "/emut", X, verbose=False)
        except AssertionError: print("the planted mistake is found"); sys.exit(0)
        sys.exit("NOT FOUND: the planted mistake")
    v = chk.run(chk.S + "/emut", X, verbose=False); c = collections.Counter((n[0], x) for n, x in v.items()); print(dict(c)); assert c["p", "ACCEPT"] > int(sys.argv[2]) // 4
