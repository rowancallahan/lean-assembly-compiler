#!/usr/bin/env python3
"""chain.py CHECK W [N] [SEED]: all stages of FORMS.md and FUNS.md one after the other, in front of nano's rules with SmlSpec (CHECK: numrule/check.lean built with Testing/nano/arrays/small.patch), against Lean, verdicts and values.
N random programs (600) that mix the forms; two thirds have something in an odd place. Then the same programs with the stages in another order. UNPROVEN test glue.
The order: names (dots, namespaces) - forms (comments, deriving, abbrev) - numbers (0, 1, j + 2) - functions and operators - then nano's own stages, SmlSpec first."""
import collections, os, random, re, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path[:0] = [H, H + "/../lists"]; import both, names, forms, numbers_, funs
CHK, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 600; SEED = sys.argv[4] if len(sys.argv) > 4 else "1"; R = random.Random(SEED + "chain"); No = forms.No
both.INP = [[], [1, 2, 3], [7, 7, 7], [200, 3, 9], [0, 255, 1]]
def functions(t):  # a program without a function as a value and without an instance passes unchanged, as in the compiler
    if not re.search(r"\binstance\b|\bfun\b|·|→ UInt64\) ?\(|\(\w+ : UInt64 → |\((\w+ )+: \w+ → |\bon\w*\b", t): return t
    return funs.text(funs.Stage(t).run())
STAGES = {"names": names.names, "forms": forms.forms, "numbers": numbers_.numbers, "functions": functions}; ORDER = ["names", "forms", "numbers", "functions"]
def chain(t, order=ORDER):
    for s in order:
        try: t = STAGES[s](t)
        except (No, funs.No) as e: return None, f"{s}: " + re.sub(r"line \d+: |`[^`]*`", "..", str(e))
        except (AssertionError, KeyError, ValueError, IndexError, StopIteration, TypeError) as e: return None, f"{s} cannot read it: {type(e).__name__}"  # the prototypes read a part of Lean only; counted below
    return t, None
def program(nasty):
    odd = lambda p=.1: nasty and R.random() < p; U = "UInt64"; out = []; ns = []; doc = lambda: R.choice(["/-- a -/ ", "/-- two\n  lines -/\n", "/-- x : UInt64 | 0 => 1 -/\n", "-- c\n", "", "", ""]); D = []; big = R.choice(["AES", "Lib", "A"]); alias = None; wd = None
    if R.random() < .7: ns = [big]; out.append(f"namespace {big}\n")
    if R.random() < .6: alias = R.choice(["Num", "Key"]); out.append(f"{doc()}abbrev {alias} := UInt64\n")
    ty = lambda: alias if alias and R.random() < .5 else U
    f1, f2 = ("lo", "hi") if not odd() else R.choice([("k", "x"), ("g", "f")])
    if R.random() < .75:
        wd = "Word"; d = lambda: R.choice(["", "", "/-- the field -/\n  ", "/-- f : Nat -/ "]) if not odd(.05) else "/-- a -/ /-- b -/ "
        out.append(f"{doc()}structure Word where\n  {d()}{f1} : {ty()}\n  {d()}{f2} : {ty()}\n" + R.choice(["", "  deriving DecidableEq, Repr, Inhabited\n", "deriving BEq\n"] if not odd() else ["  deriving Foo\n"]))
        if R.random() < .7:
            inner = R.random() < .6; n = "" if inner else "Word."; out.append(("namespace Word\n" if inner else "") + f"instance : XorOp Word := ⟨fun a b => ⟨a.{f1} ^^^ b.{f1}, a.{f2} + b.{f2}⟩⟩\n" * (R.random() < .7) + f"{doc()}def {n}map (f : {ty()} → {ty()}) (w : Word) : Word := ⟨f w.{f1}, f w.{f2}⟩\ndef {n}sum (w : Word) : {ty()} := w.{f1} * 3 + w.{f2}\n" + ("end Word\n" if inner else "")); wd = "ops" if "instance" in out[-1] else "map"
    out.append(f"def trip (a : {ty()}) : UInt64 × UInt64 × UInt64 := (a + 1, a * 3, a % 7)\n")
    def e(L, d, h=None):  # a number; h: the name of a function parameter
        r = R.random()
        if d == 0 or r < .2: return R.choice(L + ["3", "11"])
        if r < .45: return f"({e(L, d - 1, h)} {R.choice(['+', '*', '^^^', '-', '&&&'])} {e(L, d - 1, h)})"
        if r < .55: return f"({R.choice(['min', 'max'])} {e(L, d - 1, h)} {e(L, d - 1, h)})"
        if r < .7 and h: return f"({h} {e(L, d - 1, h)})"
        if r < .8 and wd in ("map", "ops"): return f"({w(L, d - 1, h)}).sum" if R.random() < .5 else f"(Word.sum {w(L, d - 1, h)})"
        if D: n, ps = R.choice(D); return "(" + " ".join([n] + [fn(L, d - 1, h) if p == "F" else str(R.randint(0, 5)) if p == "N" else e(L, d - 1, h) for p in ps]) + ")"
        return f"(if {e(L, d - 1, h)} < {R.choice(L)} then {e(L, 0)} else {e(L, 0)})"
    def w(L, d, h):
        r = R.random()
        if r < .45 or d <= 0: return f"(Word.mk {e(L, 0)} {e(L, 0)})"
        if r < .7 and wd == "ops": return f"({w(L, d - 1, h)} ^^^ {w(L, d - 1, h)})"
        return f"(Word.map {fn(L, d - 1, h)} {w(L, d - 1, h)})"
    def fn(L, d, h):
        r = R.random(); one = [n for n, p in D if p == ["U"]]; two = [n for n, p in D if p == ["U", "U"]]
        if h and r < .25: return h
        if one and r < .5: return R.choice(one)
        if two and r < .65: return f"({R.choice(two)} {e(L, 0)})"
        if r < .8: return f"(· {R.choice('+*')} {e(L, 0)})"
        x = R.choice(["z", "a", "b"]); return f"(fun {x} => {e(L + [x], d if d > 0 else 0, h)})"
    def block(L, h):
        s = ""; L = L[:]
        for _ in range(R.choice([0, 1, 1, 2])):
            r = R.random(); x = R.choice(["p", "q", "a", "b"])
            if r < .35: v = R.sample(["p", "q", "r", "_", "a"], 3); s += f"let ({', '.join(v)}) := trip {e(L, 1, h)}\n    "; L = [y for y in L if y not in v] + [y for y in v if y != '_']
            elif r < .6: s += f"let c := {e(L, 1, h)} {R.choice(['<', '≤', '>', '=='])} {R.choice(L or ['u'])}\n    let {x} := if c then {e(L, 1, h)} else {e(L, 0)}\n    "; L = [y for y in L if y != x] + [x]
            else: s += f"let {x}{' : ' + ty() if R.random() < .5 else ''} := {e(L, 1, h)}\n    "; L = [y for y in L if y != x] + [x]
        return s, L
    for i in range(R.randint(2, 4)):
        n = R.choice(["f", "g", "h", "k"]) + str(i); r = R.random(); h = "s" if R.random() < .4 else None; F = f" (s : {ty()} → {ty()})" if h else ""; xs = R.sample(["a", "b", "x", "k"], R.choice([1, 2])); 
        if odd(.08) and D: xs[0] = D[0][0]
        if r < .4:
            s, L = block(xs, h); out.append(f"{doc()}def {n}{F}{''.join(f' ({x} : {ty()})' for x in xs)} : {ty()} :=\n    {s}{e(L, 2, h)}\n"); D.append((n, ["F"] * bool(h) + ["U"] * len(xs)))
        else:
            K = R.choice([1, 1, 2, 3]); J = R.choice(["j", "n"]); arr = f"(fuel : Nat) → " + (f"({' '.join(xs)} : {ty()}) → " if R.random() < .6 else f"{ty()} → " * len(xs)) if R.random() < .5 else "Nat → " + f"{ty()} → " * len(xs)
            rows = []
            for v in range(K): ys = xs if R.random() < .6 else R.sample(["a", "b", "x", "k"], len(xs)); s, L = block(ys, h); rows.append(f"  | {v}, {', '.join(ys)} =>\n    {s}{e(L, 1, h)}\n")
            s, L = block(xs, h); again = f"{n}{' s' if h else ''} {f'({J} + {K - 1})' if K > 1 else J} {' '.join(e(L, 1, h) for _ in xs)}"; rows.append(f"  | {J} + {K}, {', '.join(xs)} =>\n    {s}{again}{R.choice(['', ' + ' + e(L, 0)])}\n")
            if odd(.1): R.shuffle(rows)
            if odd(.05): rows.pop(R.randrange(len(rows)))
            out.append(f"{doc()}def {n}{F} : {arr}{ty()}\n{''.join(rows)}"); D.append((n, ["F"] * bool(h) + ["N"] + ["U"] * len(xs)))
    b = e(["u", "v"], 3); o = e(["u", "v"], 3); body = f"\n  let u := rd x 0\n  let v := rd x 1\n  put (put (put [] {b}) ({o} >>> 3)) {e(['u', 'v'], 2)}\n"
    if ns and R.random() < .6: out.append(f"def run (x : List UInt8) : List UInt8 :={body}end {big}\ndef m (x : List UInt8) : List UInt8 := {big}.run x\n")
    else: out.append(f"def m (x : List UInt8) : List UInt8 :={body}" + f"end {big}\n" * bool(ns)); ns and out.append(f"def m (x : List UInt8) : List UInt8 := {big}.m x\n")
    return "".join(out)
def hurt(t):
    """one word swapped, dropped, doubled or replaced"""
    w = re.findall(r"/--.*?-/|\w+|:=|=>|→|×|\^\^\^|&&&|>>>|[^\w\s]|\s+", t, re.S); i = [j for j, x in enumerate(w) if x.strip() and x != "def"]; a = R.choice(i); k = R.choice(["swap", "drop", "dup", "rep", "rep", "rep"])
    if k == "swap": b = R.choice(i); w[a], w[b] = w[b], w[a]
    elif k == "drop": w[a] = ""
    elif k == "dup": w[a] += " " + w[a]
    else: w[a] = R.choice(["a", "b", "x", "u", "s", "k", "n", "0", "1", "2", "(", ")", ",", "_", "Nat", "Word", "Word.sum", "UInt64", "Bool", "let", "trip", ":=", "+", "·", "end", "/-- a -/", "map", "|"] + re.findall(r"def (\w+)", t))
    return "".join(w)
def compare(P, L, order, show=False):
    T = [chain(p, order) for p in P]; K = [i for i, (t, _) in enumerate(T) if t is not None]; A = dict(zip(K, both.nano(CHK, W + "/n", [T[i][0] for i in K]))); C = collections.Counter(); why = collections.Counter(); bad = 0
    for i, (p, (b, err)) in enumerate(zip(P, L)):
        a, w = A.get(i, (None, T[i][1])); s = "WRONG" if a is not None and a != b else "same" if a is not None else "refused only here" if b is not None else "refused by both"; C[s] += 1; bad += s == "WRONG"
        if s == "refused only here": why[w if i not in A else "nano: " + w] += 1; open(f"{W}/only{i}.lean", "w").write(p + "\n/- " + w + "-/\n" + (T[i][0] or ""))
        if s == "WRONG" and show and bad < 6: print(f"WRONG {i}: ours {a!r:.60} Lean {b or err!r:.120}\n{p}\n--- ours\n{T[i][0]}")
    return bad, C, why
if __name__ == "__main__":
    P = [hurt(program(False)) if i % 3 == 2 else program(i % 3 > 0) for i in range(N)]; L = both.lean(W + "/l", P); bad, C, why = compare(P, L, ORDER, True)
    print(f"seed {SEED}, {N} programs, {sum(b is not None for b, _ in L)} right in Lean: {dict(C)}"); [print(f"  {n:4} {w}") for w, n in why.most_common(14)]
    E = collections.Counter(re.sub(r"`[^`]*`|\d+", "..", e)[:70] for b, e in L if b is None); print("Lean's reasons:", E.most_common(5))
    for o in (["forms", "names", "numbers", "functions"], ["names", "numbers", "forms", "functions"], ["names", "forms", "functions", "numbers"], ["functions", "names", "forms", "numbers"], ["numbers", "names", "forms", "functions"]):
        b, c, _ = compare(P, L, o); print(f"order {' '.join(o)}: {c['same']} same, {c['WRONG']} wrong")
    sys.exit(bad > 0)
