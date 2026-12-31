#!/usr/bin/env python3
"""namestest.py OUTDIR [N] [SEED]: names.py against Lean, as formstest.py does it: random programs in which few short names stand for many defs, in namespaces inside of each other, and names.txt. A wrong meaning gives another value, since every def has its own factor."""
import re, sys
A = sys.argv; sys.argv = A[:2] + ["0"] + A[3:4]; import formstest as FT, names as M; T = FT.T; R = FT.R; N = int(A[2]) if len(A) > 2 else 150
def program(nasty):
    odd = lambda p=.1: nasty and R.random() < p; out = []; ns = []; D = []; S = []; prime = iter([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79])  # D: (full name, parameter types); S: full names of structures
    U = "UInt64"; full = lambda n: ".".join(ns + [n])
    def ref(f):  # a name for f from here: often shortened by what the namespaces give
        p = f.split("."); k = 0
        while k < len(ns) and k < len(p) - 1 and ns[k] == p[k]: k += 1
        j = R.choice([0, k, k, k]) if not odd() else R.randint(0, len(p) - 1); return ".".join(p[j:])
    def val(t, L, d):
        """an expression of type t from the local names L"""
        c = [x for x, u in L if u == t]
        if t == U:
            r = R.random(); w = [(x, u) for x, u in L if u != U]
            if r < .2 and w: return R.choice(w)[0] + ".a"
            if r < .55 and D and d:
                f, ps, u = R.choice(D)
                if u == U:
                    at = next((i for i, p in enumerate(ps) if p != U), None)
                    if at is not None and R.random() < .7: rest = [arg(p, L, d - 1) for i, p in enumerate(ps) if i != at]; q = [x for x, v in L if v == ps[at]]; h = R.choice(q) if q and R.random() < .8 else f"({ref(ps[at])}.mk {arg(U, L, 0)})"; e = " ".join([h + "." + f.split(".")[-1]] + rest); return f"({e})" if rest or R.random() < .5 else e
                    return "(" + " ".join([ref(f)] + [arg(p, L, d - 1) for p in ps]) + ")"
            if r < .75 and d: return f"({val(U, L, d - 1)} {R.choice('+*')} {val(U, L, d - 1)})"
            return R.choice(c) if c else str(R.randrange(9))
        if c and R.random() < .7: return R.choice(c)
        g = [f for f, ps, u in D if u == t and ps == [t]]
        if g and c and R.random() < .6: f = R.choice(g); return f"({ref(f)} {R.choice(c)})" if R.random() < .5 else f"{R.choice(c)}.{f.split('.')[-1]}"
        return f"⟨{val(U, L, 0)}⟩"
    def arg(t, L, d): return val(t, L, d)
    for _ in range(R.randint(6, 13)):
        r = R.random()
        if r < .2 and len(ns) < 3: n = R.choice(["A", "B", "W", "AES"]) if R.random() < .8 else "A.B"; ns += n.split("."); out.append(f"namespace {n}\n")
        elif r < .3 and ns: n = ns.pop(); out.append(f"end {n if not odd() else R.choice(['A', '', 'B'])}\n")
        elif r < .45:
            n = R.choice(["W", "V", "W", "B.V"]); f = full(n)
            if f in S and not odd(): continue
            out.append(f"structure {n} where\n  a : UInt64\n"); S.append(f)
        else:
            if len(D) > 7: continue
            t = R.choice(S) if S and R.random() < .7 else None; n = R.choice(["f", "g", "k", "h"]); pre = t.split(".")[-1] + "." if t and R.random() < .6 else R.choice(["", "", "", "A.", "W."]); f = full(pre + n)
            if any(f == x[0] for x in D) and not odd(): continue
            ps = R.choice([[t], [t], [U, t], [t, U], [t, t]]) if t else R.choice([[U], [U, U]]); u = t if t and ps == [t] and R.random() < .3 else U; old = ns; ns = f.split(".")[:-1]
            xs = R.sample(["x", "y", "z"], len(ps)) if not odd() else R.sample(["f", "g", "k", "W", "x", "a"], len(ps)); L = list(zip(xs, ps)); p = next(prime)
            if u == U and R.random() < .25:
                again = R.choice([ref(f), n]) + " " + " ".join(["n"] + [x if q != U else f"({x} * 2)" for x, q in L]); out.append(f"def {pre}{n} : {' → '.join(['Nat'] + [ref(q) if q != U else q for q in ps])} → UInt64\n  | 0, {', '.join(xs)} => {val(U, L, 1)} + {p}\n  | n + 1, {', '.join(xs)} => {again} + {p}\n"); ns = old; D.append((f, ["Nat"] + ps, "loop")); continue
            b = f"{val(U, L, 2)} * {p} + {next(prime)}"
            if R.random() < .3: q = R.choice(["u", "x"]) if not odd() else "k"; b = f"let {q} : UInt64 := {b}\n  {val(U, L + [(q, U)] if q not in xs else [(a, b0) for a, b0 in L if a != q] + [(q, U)], 1)} + {q}"
            out.append(f"def {pre}{n} {' '.join(f'({x} : {ref(q) if q != U else q})' for x, q in L)} : {ref(u) if u != U else u} :={R.choice([' ', chr(10) + '  '])}{b if u == U else '⟨' + b + '⟩'}\n"); ns = old; D.append((f, ps, u))
    while ns: out.append(f"end {ns.pop()}\n")
    e = "[]"
    for f, ps, u in D: c = " ".join([f] + ["3" if p == "Nat" else R.choice(["a", "b"]) if p == U else f"⟨{R.choice('ab')}⟩" for p in ps]); e = f"(put {e} ({c if u != 'loop' and u == U or u == 'loop' else '(' + c + ').a'}))"
    return "".join(out) + f"def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0\n  let b := rd x 1\n  {e}\n"
PLANTS = [("return s.me, []", "break"), ("for i in range(len(ns), -1, -1):", "for i in range(len(ns) + 1):"), ('ns = me.split(".")[:-1]', "pass"), ('if q and s.G[q]["kind"] != "field": s.no(j, f"`{p[0]}` is a local', 'if 0: s.no(j, f"`{p[0]}` is a local'), ("if o != full and o in s.words or", "if")]
# not planted, because nano refuses the result anyway: the longest name first, the place of the argument, two methods of one name (the types do not fit), a def that means itself
if __name__ == "__main__":
    FT.G.forms = lambda t: M.names(t); hand = [c for c in re.split(r"^===.*\n", open(f"{T.H}/names.txt").read(), flags=re.M)[1:]]; P = hand + [program(R.random() < .5) for _ in range(N)]; b, ok, right, lost = FT.both(P)
    print(f"seed {FT.SEED}, {len(P)} programs: {ok} accepted with Lean's values, {b} wrong, {right} refused by both, {sum(lost.values())} refused only here:"); [print(f"  {n:4} {w}") for w, n in sorted(lost.items(), key=lambda q: -q[1])]
    src = open(f"{T.H}/names.py").read()
    for x, y in PLANTS: assert src.count(x) == 1, x; exec(compile(src.replace(x, y), "planted", "exec"), M.__dict__); q = FT.both(P[:len(hand) + 60], True)[0]; print(("found   " if q else "MISSED  ") + x[:80].replace("\n", " ")); b += not q
    print("all good" if not b else f"{b} BAD"); sys.exit(b > 0)
