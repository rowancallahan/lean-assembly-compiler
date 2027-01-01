#!/usr/bin/env python3
"""numberstest.py OUTDIR [N] [SEED]: numbers_.py against Lean, as formstest.py does it: random equations by number, in any order, with overlaps and gaps, and numbers.txt"""
import re, sys
A = sys.argv; sys.argv = A[:2] + ["0"] + A[3:4]; import formstest as FT, numbers_ as M; T = FT.T; R = FT.R; N = int(A[2]) if len(A) > 2 else 150
def program(nasty):
    odd = lambda p=.12: nasty and R.random() < p; out = []; D = []
    for q in range(R.randint(1, 3)):
        K = R.randint(1, 4) if not odd(.05) else 0; vs = list(range(K)) + [v for v in (K, K + 1, K + 3) if R.random() < .2]; c = R.randint(1, 3); f = f"f{q}"
        if odd() and vs: vs.remove(R.choice(vs))
        if odd(): vs.append(R.randint(0, 6))
        arms = [str(v) if not odd(.05) else hex(v) for v in vs]; R.shuffle(arms); arms.insert(R.randint(0, len(arms)) if nasty and R.random() < .3 else len(arms), None); rows = []
        for p in arms:
            xs = R.sample(["a", "b", "c", "n1", "c1", "x"], c); xs = [x if R.random() < .85 else "_" for x in xs]; L = [x for x in xs if x != "_"]; J = R.choice(["j", "n", "n1", "k"]); J = J if J not in L else "i"; step = p is None
            def e(d):
                r = R.random()
                if r < .4 and L: return R.choice(L)
                if r < .75 and d: return f"({e(d - 1)} {R.choice('+*')} {e(d - 1)})"
                if r < .85 and d: return f"(if {e(0)} < {e(d - 1)} then {e(d - 1)} else {e(d - 1)})"
                if D and r < .95 and d: g, h = R.choice(D); return f"({g} {R.choice([0, 1, 2, 3, 5]) if not (step and R.random() < .5) else R.choice([f'({J} + {K - 1})', f'({J} + {K})', J]) if K > 1 else J} {' '.join(e(0) for _ in range(h))})"
                return str(R.randrange(99))
            b = e(2)
            if step and R.random() < .8: b = f"{f} {f'({J} + {K - 1})' if K > 1 else J} {' '.join(e(1) for _ in range(c))} * 3 + {b}" if not odd() else f"{f} {R.choice([J, f'({J} + 1)', f'({J} + {K})', f'({K - 1} + {J})'])} {' '.join(e(1) for _ in range(c))}"
            if R.random() < .35 and L: x = R.choice(L) if R.random() < .6 else "y"; b = f"let {x} : UInt64 := {e(1)}{R.choice(['; ', chr(10) + '    '])}{x} + {b}"
            if odd(.06): b = f"match {R.choice(L or ['3'])} with\n    | 0 => {b}\n    | _ => 5"
            if odd(.05): xs[-1] = "0"
            pat = p if not step else f"{J} + {K}" if not odd(.05) else R.choice([J, "_", f"({J} + {K})", f"{K} + {J}"]); rows.append(f"{'  ' if not odd(.04) else R.choice(['', '    '])}| {', '.join([pat] + xs)} =>{R.choice([' ', chr(10) + '    '])}{b}\n")
        out.append(f"def {f} : Nat{' → UInt64' * c} → UInt64\n" + "".join(rows)); D.append((f, c))
    e = "[]"
    for f, c in D:
        for i in R.sample(range(8), 5): e = f"(put {e} ({f} {i} {' '.join(R.choice(['a', 'b', '(a + b)']) for _ in range(c))}))"
    return "".join(out) + f"def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0\n  let b := rd x 1\n  {e}\n"
PLANTS = [("minus; r = n if q == 0", "minus; r = n if q >= 0"), ("== {v - 1} then", "== {v} then"), ("if v in seen or st", "if st"), ("v >= int(arms", "v > int(arms"), ("if miss or K == 0:", "if 0:"), ("text(st, K - 1)", "text(st, 0)"), ("names = {x.w for x in T}", "names = set()")]  # not planted: the rule about a `match` inside; without it the number of patterns differs, since nano wants two or more
if __name__ == "__main__":
    FT.G.forms = lambda t: M.numbers(t); hand = [c for c in re.split(r"^===.*\n", open(f"{T.H}/numbers.txt").read(), flags=re.M)[1:]]; P = hand + [program(R.random() < .6) for _ in range(N)]; b, ok, right, lost = FT.both(P)
    print(f"seed {FT.SEED}, {len(P)} programs: {ok} accepted with Lean's values, {b} wrong, {right} refused by both, {sum(lost.values())} refused only here:"); [print(f"  {n:4} {w}") for w, n in sorted(lost.items(), key=lambda q: -q[1])]
    src = open(f"{T.H}/numbers_.py").read()
    for x, y in PLANTS: assert src.count(x) == 1, x; exec(compile(src.replace(x, y), "planted", "exec"), M.__dict__); q = FT.both(P[:len(hand) + 60], True)[0]; print(("found   " if q else "MISSED  ") + x[:80].replace("\n", " ")); b += not q
    print("all good" if not b else f"{b} BAD"); sys.exit(b > 0)
