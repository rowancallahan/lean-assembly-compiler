#!/usr/bin/env python3
"""derive.py CHECK W [N] [SEED]: `deriving` behind types with fields (Nano/Lexer/FrmSpec.lean): nano's rules (CHECK: numrule/check.lean) against Lean, verdicts and values, on N random programs (1500), two thirds with something in an odd place. UNPROVEN test glue."""
import collections, os, random, re, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path[:0] = [H + "/../lists"]; import both
CHK, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 1500; SEED = sys.argv[4] if len(sys.argv) > 4 else "1"; R = random.Random(SEED + "derive")
C4 = ["DecidableEq", "BEq", "Repr", "Inhabited"]; both.INP = [[], [1, 2, 3], [200, 3, 9]]
def program(nasty):
    odd = lambda p=.1: nasty and R.random() < p; T = {}; out = []; use = []  # T: name -> (kind, fields, classes)
    full = R.random() < .4  # as people write it: the same classes everywhere
    def classes(inner):
        ok = [c for c in C4 if all(c in T[i][2] or c == "BEq" and "DecidableEq" in T[i][2] for i in inner)]; l = ok if full else R.sample(ok, R.randint(0, len(ok)))
        if odd(.25): l = R.sample(C4, R.randint(1, 4))
        if odd(.04): l = l + [R.choice(["Foo", "Ord", "BEq", "Hashable"])]
        return l
    def derive(l):
        if not l: return "" if not odd(.05) else "deriving\n"
        s = "deriving " + R.choice([", ", ",", " , "]).join(l); s = s if not odd(.06) else R.choice([s + ",", s + "\nderiving Repr", "/-- d -/ " + s, s + " x", s.replace(",", " ", 1)]); return R.choice(["  ", "", "    "]) + s + R.choice(["\n", "\n", "  -- c\n"])
    for i in range(R.randint(1, 5)):
        r = R.random(); own = list(T); n = R.choice(["P", "Q", "Word", "Color", "Shape"]) + str(i)
        ft = lambda: R.choice(["UInt64", "UInt64", "UInt64", "Buf", "Bytes", "Nat", "Bool"] + own * 3) if R.random() < .97 else "Option UInt64"
        if r < .25:
            l = classes([]); d = derive(l); out.append(f"inductive {n} where\n  | r{i}\n  | g{i}\n{d}" if R.random() < .7 else f"inductive {n} where | r{i} | g{i} {d.strip() or ''}\n"); T[n] = ("enum", [], l); use.append(f"(match {n}.r{i} with\n    | .r{i} => 3\n    | .g{i} => 4)")
        elif r < .8:
            fs = [(f"f{j}" if not odd(.05) else R.choice(own or ["a"]), ft()) for j in range(R.randint(1, 3))]; inner = [t for _, t in fs if t in T]; l = classes(inner); T[n] = ("structure", fs, l)
            out.append(f"structure {n} where\n" + "".join(f"  {f} : {t}\n" for f, t in fs) + derive(l))
            if all(t == "UInt64" for _, t in fs): use.append(f"(let p : {n} := ⟨{', '.join('u' for _ in fs)}⟩; p.{fs[0][0]})")
        else:
            t = ft(); t = t if t in T or t == "UInt64" else "UInt64"; inner = [t] if t in T else []; l = classes(inner); T[n] = ("sum", [("a", t)], l); out.append(f"inductive {n} where\n  | c{i} (a : {t})\n  | e{i}\n{derive(l)}"); use.append(f"(match {n}.e{i} with\n    | .c{i} _ => 5\n    | .e{i} => 6)")
        if odd(.05): out.append(derive(["Repr"]))
        if R.random() < .3: out.append(f"def d{i} (x : UInt64) : UInt64 := x + {i}\n")
    e = [f for f in T if T[f][0] == "enum"]
    if e and R.random() < .5: q = R.choice(e); out.append(f"def eq (a : {q}) (b : {q}) : Bool := a {R.choice(['==', '!='])} b\n")
    st = [f for f in T if T[f][0] == "structure"]
    if st and odd(.1): q = R.choice(st); out.append(f"def eqs (a : {q}) (b : {q}) : Bool := a == b\n")
    if odd(.08): R.shuffle(out)
    b = "[]"
    for x in R.sample(use, min(len(use), 3)): b = f"put {b} {x}" if b == "[]" else f"put ({b}) {x}"
    return "".join(out) + f"def m (x : List UInt8) : List UInt8 :=\n  let u := rd x 0\n  {b}\n"
if __name__ == "__main__":
    P = [program(i % 3 > 0) for i in range(N)]; A = both.nano(CHK, W, P); L = both.lean(W, P); C = collections.Counter(); why = collections.Counter(); bad = 0
    for i, (p, (a, w), (b, err)) in enumerate(zip(P, A, L)):
        d = "deriving" in p; s = "WRONG" if a is not None and a != b else "same" if a is not None else "refused only here" if b is not None else "refused by both"; C[s + (" (with deriving)" if d else "")] += 1; bad += s == "WRONG"
        if s == "refused only here" and d: why[w] += 1; open(f"{W}/only_{w.split()[0]}{i}.lean", "w").write(p)
        if s == "WRONG" and bad < 5: print(f"WRONG {i}: {a!r:.50}, Lean {b or err!r:.150}\n{p}")
    print(f"seed {SEED}, {N} programs: {dict(sorted(C.items()))}; refused only here: {dict(why)}"); E = collections.Counter(re.sub(r"`[^`]*`", "..", e)[:60] for b, e in L if b is None); print("Lean's reasons:", E.most_common(5)); assert C["same (with deriving)"] * 5 > N; sys.exit(bad > 0)
