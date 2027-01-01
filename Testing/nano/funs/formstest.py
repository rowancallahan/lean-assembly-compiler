#!/usr/bin/env python3
"""formstest.py OUTDIR [N] [SEED]: forms.py against Lean. Random programs with `abbrev`, /-- comments and `deriving`, two thirds with something in a wrong or odd place (N, 150). For each: what the stage and nano accept, Lean must accept, and
the values of Lean on the user's text, Lean on the text without the forms, and nano's machine code must be equal. What Lean accepts and we refuse is counted, with the reason."""
import os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True; A = sys.argv; sys.argv = A[:2]; import test as T, forms as G; sys.argv = A
O = T.O; N = int(A[2]) if len(A) > 2 else 150; SEED = A[3] if len(A) > 3 else "1"; R = random.Random(SEED + "forms")
DOC = ["/-- a -/", "/-- two\n  lines -/", "/---/", "/-- - -/", "/-- a /- b -/ c -/", "/-- x : UInt64 -/", "/-- | y -/", "/-- a --/ -/", "/-! m -/", "/- c -/", "-- c\n"]
def program(nasty):
    """structures, enums, names for types; `odd` puts something where it does not belong"""
    ODD = R.random() * 1.2; odd = lambda p=.12: nasty and R.random() < p * ODD; doc = lambda: R.choice(DOC[:6] if not odd(.3) else DOC); L = []; types = {"UInt64": "UInt64"}; structs = {}; enums = {}; cls = {}; ns = ["Byte", "Num", "V", "P", "Key", "B"]
    def ty(): return R.choice([t for t in types if types[t] == "UInt64"] * 3 + list(structs) + [t for t in types if types[t] in structs])
    def classes(inner): c = [x for x in G.CLASS if all(x in cls[i] or G.INSTEAD.get(x) in cls[i] for i in inner)] if not odd(.3) else list(G.CLASS) + ["ToString", "Foo"]; c.sort(); return R.sample(c, min(len(c), R.randint(1, 3)))
    for i in range(R.randint(2, 5)):
        r = R.random()
        if r < .35:
            n = R.choice(ns) if odd(.2) else next((x for x in R.sample(ns, len(ns)) if x not in types and x not in structs), None)
            if n is None: continue
            t = ty(); t0 = types.get(t, t); L.append(("" if R.random() < .7 else doc() + "\n") + f"{R.choice(['', '', '', 'private ', ' ']) if nasty else ''}abbrev {n}{' : Type' if R.random() < .3 else ''} :={R.choice([' ', ' ', chr(10) + '  '])}{t if R.random() < .8 else '(' + t + ')'}\n"); types[n] = t0
        elif r < .8:
            n = f"S{i}"; col = "  " if not odd(.1) else R.choice([" ", "    ", ""]); fs = []; out = [f"structure {n} where"]
            for j in range(R.randint(1, 4)):
                f = f"f{j}" if not odd(.08) else R.choice(ns + ["deriving", "f0"]); t = ty(); c = col if not odd(.08) else R.choice(["", " ", "   ", "      "]); q = R.random()
                if q < .45: d = doc(); g = "" if not odd(.15) else R.choice(["", " ", "    "]); out.append(f"{c if g == '' else g}{d}{R.choice([' ', chr(10) + c, chr(10) + c])}{f} : {t}")
                elif odd(.1): out[-1] += R.choice([" ", "; "]) + f"{f} : {t}"
                elif odd(.08): out.append(f"{c}{doc()} {doc()}\n{c}{f} : {t}")
                elif odd(.1): out.append(f"{c}{doc()}\n{c}{f} {f}x : {t}"); fs.append((f + "x", t))
                else: out.append(f"{c}{f} : {t}")
                fs.append((f, t))
            if odd(.1): out.append("  " + doc())
            inner = {types.get(t, t) for _, t in fs} & set(structs); cls[n] = []
            if R.random() < .6: cls[n] = classes(inner); d = "deriving " + R.choice([", ", ",", " , "]).join(cls[n]); d = d if not odd(.08) else R.choice([d + ",", "deriving", d + "\nderiving Repr", d + " " + doc()]); out.append(R.choice(["  ", "", "    "]) + d) if R.random() < .85 else out.__setitem__(-1, out[-1] + " " + d)
            structs[n] = fs; L.append("\n".join(out) + "\n")
        else:
            n = f"E{i}"; out = [f"inductive {n} where"]
            for c in ("x", "y", "z"): q = R.random(); out.append("  " + (doc() + R.choice([" ", "\n  ", "\n"]) if q < .3 or odd(.1) else "") + "| " + (doc() + " " if .3 < q < .45 or odd(.05) else "") + c)
            cls[n] = classes(set()) if R.random() < .6 else []; out += ["  deriving " + ", ".join(cls[n])] if cls[n] else []; enums[n] = 1; L.append("\n".join(out) + "\n")
    def val(t, d=0): t = types.get(t, t); return R.choice(["a", "b", "(a + b)", "3"]) if t == "UInt64" else "⟨" + ", ".join(val(u) for _, u in structs[t]) + "⟩"
    def num(e, t):
        t = types.get(t, t)
        if t == "UInt64": return e
        f, u = R.choice(structs[t]); return num(f"{e}.{f}", u)
    E = []
    for k, t in enumerate([t for t in list(types) + list(structs) if t != "UInt64"]):
        p = R.choice(["v", "v", "x"]) if not odd(.1) else R.choice(ns); L.append(f"def g{k} ({p} : {t}) (k : {R.choice([u for u in types if types[u] == 'UInt64'])}) : UInt64 := {num(p, t)} * 3 + k\n"); E.append(f"g{k} {val(t)} b" if types.get(t, t) in structs else f"g{k} {val(t)} a")
    for n in enums: L.append(f"def h{n} (c : {n}) : UInt64 := match c with\n  | .x => 1\n  | .y => 2\n  | .z => 3\n"); E.append(f"h{n} {n}.y")
    if odd(.15): R.shuffle(L)
    if odd(.1): L.insert(R.randint(0, len(L)), doc() + "\n")
    e = "[]"
    for x in E: e = f"put {e} ({x})"; e = f"({e})"
    return "".join(L) + f"def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0\n  let b := rd x 1\n  {e}\n"
def one(k_t):
    k, t = k_t; f = f"{O}/f{k}"; tail = "".join(f"\n#eval m {i}" for i in ([], [3, 4], [255, 7, 9])); r = {"t": t, "why": None}
    try: u = G.forms(t)
    except G.No as e: r["why"] = "stage: " + re.sub(r"line \d+: |`[^`]*`", "", str(e)); u = None
    except (KeyError, IndexError): assert PLANTED[0], t; r["why"] = "planted: it stops"; u = None
    open(f + "a.lean", "w").write(T.PRE + "\n" + t + tail); la = T.lean(f + "a.lean"); r["lean"] = "error" not in la; r["la"] = la
    if u is None: return r
    open(f + ".nano", "w").write(u); os.path.exists(f + ".rv") and os.remove(f + ".rv"); subprocess.run([f"{O}/nanorun", f"{T.V}/B2.bin", f + ".nano", f + ".rv", "600"], capture_output=True)
    if not os.path.getsize(f + ".rv"): r["why"] = "nano: " + re.sub(r"line \d+: |`[^`]*`", "", T.why(f + ".nano")); return r
    open(f + "b.lean", "w").write(T.PRE + "\n" + u + tail); r["lb"] = T.lean(f + "b.lean"); w = [bytes(map(int, re.findall(r"\d+", l))) for l in la.split("\n") if l.startswith("[")]; r["ok"] = la == r["lb"]; r["u"] = u
    for i, x in zip(([], [3, 4], [255, 7, 9]), w): open(f + ".i", "wb").write(bytes(i)); subprocess.run([f"{O}/nanorun", f + ".rv", f + ".i", f + ".o", "600"], capture_output=True); r["ok"] &= open(f + ".o", "rb").read() == x
    r["ok"] &= len(w) == 3; return r
PLANTED = [False]
def both(P, stop=False):
    PLANTED[0] = stop  # only a planted mistake may stop
    bad = ok = 0; lost = {}; right = 0
    with ThreadPoolExecutor(4) as p:
        for r in p.map(one, enumerate(P)):
            if r["why"] is None:
                if r["lean"] and r["ok"]: ok += 1
                else: bad += 1; None if stop else print("BAD: " + ("the values differ" if r["lean"] else "Lean refuses it: " + next(l for l in r["la"].split("\n") if "error" in l)[-120:]) + "\n" + r["t"] + "\n--- ours\n" + r.get("u", ""))
            elif r["lean"]: lost[r["why"]] = lost.get(r["why"], 0) + 1
            else: right += 1
    return bad, ok, right, lost
PLANTS = [("elif at.col != col: s.no(j", "elif 0: s.no(j"), ("if u in s.cls and c not in s.cls[u]", "if 0 and c not in s.cls[u]"), ("skip(white(i + 3) if doc", "skip(i + 3 if doc"), ("if c not in CLASS:", "if 0:"),
    ("if k < e: s.no(k", "if 0: s.no(k"), ('if d is not None: s.no(j, "two', 'if 0: s.no(j, "two'), ('s.no(k, f"`{x.w}` is the name of a type: nothing else can have it")', "continue"), ("inner = {s.types[u][0] if u in s.types else u for u in used}", "inner = set(used)")]  # not planted: the rule about `end`; nano takes a namespace only around the whole program, so it refuses those too
if __name__ == "__main__":
    P = [c for c in re.split(r"^===.*\n", open(f"{T.H}/forms.txt").read(), flags=re.M)[1:]] + [program(R.random() < .67) for _ in range(N)]; b, ok, right, lost = both(P)
    print(f"seed {SEED}, {len(P)} programs: {ok} accepted with Lean's values, {b} wrong, {right} refused by both, {sum(lost.values())} refused only here:"); [print(f"  {n:4} {w}") for w, n in sorted(lost.items(), key=lambda q: -q[1])]
    src = open(f"{T.H}/forms.py").read()
    for x, y in PLANTS: assert src.count(x) == 1, x; exec(compile(src.replace(x, y), "planted", "exec"), G.__dict__); q = both(P, True)[0]; print(("found   " if q else "MISSED  ") + x[:80]); b += not q
    print("all good" if not b else f"{b} BAD"); sys.exit(b > 0)
