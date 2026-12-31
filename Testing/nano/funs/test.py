#!/usr/bin/env python3
"""test.py OUTDIR [N] [SEED]: the two stages of funs.py against Lean. For each program of cases.txt and N random ones (60):
Lean accepts the user's text, proves by itself that our program without functions equals it (`m_eq`, standard axioms only), and computes what nano's machine code (RISC-V, nanorun) must give on random inputs.
Programs marked `no` must be refused by the stage (Lean accepts them, but for the last one). A program with `tick`: it is computed as often as in Lean.  Then mistakes planted in the rules: each must be noticed."""
import copy, os, random, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True; import funs as F
O = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 60; SEED = sys.argv[3] if len(sys.argv) > 3 else "1"; os.makedirs(O + "/why", exist_ok=True); R = random.Random(SEED)
V = f"{H}/../v2self"; PRE = open(f"{H}/../../../Nano/Main/Prelude.lean").read()
if not os.path.exists(f"{O}/nanorun"): subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{O}/nanorun"], check=True)
class Refused(Exception): """nano refuses our text"""
def why(p): return re.sub(r"`[^`]*`", "..", subprocess.run(["bash", f"{H}/../why/why.sh", f"{O}/why", p], capture_output=True, text=True).stdout.strip())
def nano(blob, i, o, mb):
    r = subprocess.run([f"{O}/nanorun", blob, i, o, mb], capture_output=True, text=True); assert os.path.exists(o), (i, r.stderr)
    if " 0 output bytes" in r.stderr: raise Refused(why(i))
    return open(o, "rb").read()
def lean(f, *a): r = subprocess.run(["lean", "-Dlinter.all=false", *a, f], capture_output=True, text=True); return r.stdout + r.stderr
W = """structure Word where
  a : UInt64
  b : UInt64
deriving BEq
instance : XorOp Word := ⟨fun x y => ⟨x.a ^^^ y.b, x.b ^^^ y.a⟩⟩
instance : Add Word where add x y := ⟨x.a + y.a, x.b * 3 + y.b⟩
instance : Zero Word := ⟨⟨0, 9⟩⟩
def Word.map (f : UInt64 → UInt64) (w : Word) : Word := ⟨f w.a, f w.b⟩
"""
U = "UInt64"; F1 = "UInt64 → UInt64"; F2 = "UInt64 → UInt64 → UInt64"; FW = "UInt64 → Word"; FF = "Word → Word"
FT = {F1: ([U], U), F2: ([U, U], U), FW: ([U], "Word"), FF: (["Word"], "Word")}
class Gen:
    """random programs; few names, so that they hide each other"""
    def __init__(s): s.defs = []; s.n = 0
    def name(s): return R.choice(["a", "b", "k", "x", "y", "c"])
    def pick(s, env, t): l = [n for n, u in env.items() if u == t]; return R.choice(l) if l else None
    def e(s, t, env, d):
        r = R.random(); v = s.pick(env, t)
        if t in FT:
            A, B = FT[t]; g = [n for n, p, q, _ in s.defs if len(p) >= len(A) and p[len(p) - len(A):] == A and q == B and not any(u in FT and d < 1 for u in p) and not n.startswith("loop")]
            if v and r < .3: return v
            if g and r < .65: n = R.choice(g); p = next(p for m, p, _, _ in s.defs if m == n); a = [s.e(u, env, d - 1) for u in p[:len(p) - len(A)]]; return f"({n} {' '.join(a)})" if a else n
            if t == F1 and r < .75 and v is None: return f"(· {R.choice(['+', '*', '^^^'])} {s.e(U, env, 0)})"
            ns = R.sample(["a", "b", "k", "x", "y", "c"], len(A)); return f"(fun {' '.join(ns)} => {s.e(B, {**env, **dict(zip(ns, A))}, d - 1)})"
        if t == "Buf":
            if v and r < .5 or d < 1: return v or f"(bpush (bpush bnew {s.e(U, env, 0)}) {s.e(U, env, 0)})"
            return f"(({s.e('Buf', env, d - 1)} : Buf).map {s.e(F1, env, d - 1)})"
        if t == "Word":
            if v and (r < .4 or d < 1): return v
            if d < 1: return f"(⟨{s.e(U, env, 0)}, {R.randint(0, 9)}⟩ : Word)"
            if r < .6: return f"({s.e('Word', env, d - 1)} {R.choice(['+', '^^^'])} {s.e('Word', env, d - 1)})"
            if r < .65: return "(0 : Word)"
        if t == U and (d < 1 or r < .15): return v if v and R.random() < .8 else f"({R.randint(0, 99)} : UInt64)" if R.random() < .3 or not v else v
        if r < .3 and t == U: return f"({s.e(U, env, d - 1)} {R.choice(['+', '*', '-', '^^^', '&&&'])} {s.e(U, env, d - 1)})"
        if r < .38 and t == U: return f"(({s.e('Word', env, d - 1)}).{R.choice('ab')} + 1)"
        if r < .45 and t == U: return f"(bget {s.e('Buf', env, d - 1)} {R.choice(['0', '1'])})"
        if r < .5 and t == U: return f"(({s.e('Buf', env, d - 1)} : Buf).foldl {s.e(F2, env, d - 1)} {s.e(U, env, 0)})"
        if r < .56: return f"(if {s.cond(env, d - 1)} then {s.e(t, env, d - 1)} else {s.e(t, env, d - 1)})"
        if r < .7: n = s.name(); u = R.choice([U, U, "Word", "Buf", F1, F1, F2]); return f"(let {n} : {u} := {s.e(u, env, d - 1)}; {s.e(t, {**env, n: u}, d - 1)})"
        f = [n for n, u in env.items() if u in FT and FT[u][1] == t]; g = [x for x in s.defs if x[2] == t]
        if f and r < .85: n = R.choice(f); return f"({n} {' '.join(s.e(u, env, d - 1) for u in FT[env[n]][0])})"
        if g: n, p, _, loop = R.choice(g); return f"({n} {' '.join(str(R.randint(0, 4)) if u == 'Nat' else s.e(u, env, d - 1) for u in p)})"
        return s.e(t, env, d - 1)
    def cond(s, env, d):
        if R.random() < .3: return f"{s.e('Word', env, d)} {R.choice(['==', '!='])} {s.e('Word', env, d)}"
        return f"{s.e(U, env, d)} {R.choice(['<', '==', '!='])} {s.e(U, env, d)}"
    def prog(s):
        s.defs = [("Word.map", [F1, "Word"], "Word", False)]; out = [W]; q = lambda t: f"({t})" if t in FT else t
        for i in range(R.randint(2, 5)):
            if R.random() < .35: c = R.choice(["Add", "XorOp", "BEq"]); out.append(f"instance : {c} Word := ⟨fun x y => {'x.a == y.b' if c == 'BEq' else f'⟨x.b + {i}, y.a * x.a⟩'}⟩\n")  # from here on the operator means something else
            t = R.choice([U, U, "Word"]); loop = R.random() < .5; ts = [R.choice([U, U, "Word", "Buf", F1, F1, F2, FW, FF]) for _ in range(R.randint(1, 3))]; ns = R.sample(["a", "b", "k", "x", "y", "c"], len(ts)); n = f"{'loop' if loop else 'f'}{i}"; env = dict(zip(ns, ts))
            if loop:
                k = R.randint(0, len(ts) - 1) if R.random() < .4 else 0; fx = list(zip(ns, ts))[:k]; r = list(zip(ns, ts))[k:]; r.append(("s", t)); env["s"] = t  # some parameters in front of the colon
                again = " ".join([a for a, _ in fx] + ["n"] + [a if u in FT or u == "Buf" else s.e(u, env, 1) for a, u in r]); z = s.e(t, env, 1); out.append(f"def {n}{''.join(f' ({a} : {u})' for a, u in fx)} : {' → '.join(['Nat'] + [q(u) for _, u in r])} → {t}\n  | 0, {', '.join(a for a, _ in r)} => {z}\n  | n + 1, {', '.join(a for a, _ in r)} => {n} {again}\n"); s.defs.append((n, [u for _, u in fx] + ["Nat"] + [u for _, u in r], t, True))
            else: out.append(f"def {n}{''.join(f' ({a} : {u})' for a, u in zip(ns, ts))} : {t} := {s.e(t, env, 3)}\n"); s.defs.append((n, ts, t, False))
        s.defs = [d for d in s.defs]; env = {"a": U, "k": U, "w": "Word", "b": "Buf"}
        out.append(f"def m (x : List UInt8) : List UInt8 :=\n  let a : UInt64 := rd x 0\n  let k : UInt64 := rd x 1\n  let w : Word := ⟨rd x 2, a⟩\n  let b : Buf := bpush (bpush bnew k) (rd x 3)\n  put (put [] {s.e(U, env, 4)}) (({s.e('Word', env, 3)}).b >>> 5)\n"); return "".join(out)
def cases():
    L = re.split(r"^=== (ok|no) (.*)\n", open(f"{H}/cases.txt").read(), flags=re.M)[1:]; return list(zip(L[::3], L[1::3], L[2::3]))
def both(t, s, tail): return PRE + F.LIB + t + "\nnamespace Out\n" + F.text(s, False) + F.lemmas(s) + "end Out\n" + tail
def ticks(t):
    s = F.Stage(t).run(); f = "@[noinline] def tick (x : UInt64) : UInt64 := dbgTrace \"tick\" fun _ => x + 1"; u = re.sub(r"def tick .*", f, t); o = re.sub(r"def tick .*", f, F.text(s, False)); L = []
    for src, m in ((u, "m"), (u + "\nnamespace Out\n" + o + "\nend Out\n", "Out.m")):
        p = f"{O}/tick.lean"; open(p, "w").write(PRE + F.LIB + src + f"\ndef main : IO Unit := IO.println s!\"done {{{m} [3, 4, 5]}}\"\n"); r = subprocess.run(["lean", "--run", p], capture_output=True, text=True); assert "done" in r.stdout, r.stdout + r.stderr; L.append((r.stderr + r.stdout).split("\n").count("tick"))
    return L
def machine(s):
    """ONLY FOR THIS TEST: nano has no `c :: t` on a Buf yet, so for the machine such a loop becomes one with an index and a count of 65,536; the lists here have fewer than 100 numbers"""
    q = copy.copy(s); q.out = {}; q.order = []
    def sub(e, f): r = f(e) if isinstance(e, tuple) else None; return r or (tuple(sub(x, f) for x in e) if isinstance(e, tuple) else [sub(x, f) for x in e] if isinstance(e, list) else e)
    for n in s.order:
        d = s.out[n]
        if not d.get("head"): q.out[n] = d; q.order.append(n); continue
        (Z, z), (C, c) = d["rows"]; go = n + "go"; k, i = "k'" + n, "i'" + n; t = C[0][0]; v = lambda x: ("v", x); ren = dict(zip([x for x, _ in Z], [x for x, _ in C]))
        z1 = sub(z, lambda e: v(ren[e[1]]) if len(e) == 2 and e[0] == "v" and e[1] in ren else None)
        c1 = sub(c, lambda e: ("call", v(go), [v(k), v(t)] + [sub(x, lambda e: None) for x in e[2][1:]] + [("op", "+", v(i), ("n", 1))]) if len(e) == 3 and e[0] == "call" and e[1] == v(n) and e[2][0] == v(t) else None); assert repr(c1).count(repr(v(n))) == 0
        body = ("if", ("op", "<", v(i), ("call", v("bsize"), [v(t)])), ("let", d["head"], "UInt64", ("call", v("bget"), [v(t), v(i)]), c1), z1)
        q.out[go] = {"rows": [([("z'", "Nat")] + Z + [("j'", "UInt64")], z), ([(k, "Nat")] + C + [(i, "UInt64")], body)], "ret": d["ret"], "head": None}
        q.out[n] = {"params": C, "ret": d["ret"], "body": ("call", v(go), [("n", 65536)] + [v(x) for x, _ in C] + [("n", 0)])}; q.order += [go, n]
    return q
DEEP = [0]
def check(what, t, code=True):
    """None or what is wrong; the number of new defs"""
    s = F.Stage(t).run(); p = f"{O}/p"; c = [len(re.findall(r"\b(?:tick|expand)\b", x)) for x in (t, F.text(s))]
    if c[1] > c[0]: return f"a caught value is computed {c[1]} times in our text, {c[0]} in the user's", 0  # Lean's compiler merges equal calls and so hides this from `ticks`; nano does not
    ins = [[R.choice([0, 1, 2, 255, R.randrange(256)]) for _ in range(R.choice([0, 3, 4, 4, 9]))] for _ in range(6)]
    open(p + ".lean", "w").write(both(t, s, "#print axioms Out.m_eq\n" + "".join(f"#eval m {i}\n#eval Out.m {i}\n" for i in ins))); r = lean(p + ".lean")
    deep = "error" in r and all("recursion" in l for l in r.split("\n") if "error" in l); DEEP[0] += deep
    if "error" in r and not deep: return "Lean: " + r[:700], 0
    ax = None if deep else re.search(r"axioms: \[([^\]]*)\]", r); assert set(re.findall(r"[\w.]+", ax[1] if ax else "")) <= {"propext", "Classical.choice", "Quot.sound"}, ax[1]
    v = [bytes(map(int, re.findall(r"\d+", l))) for l in re.findall(r"^\[[^\]]*\]", r, re.M)]; assert len(v) == 12, r
    if v[::2] != v[1::2]: return "the values differ in Lean", 0
    if code:
        for f in (".rv", ".o"): os.path.exists(p + f) and os.remove(p + f)
        open(p + ".nano", "w").write(F.text(machine(s))); nano(f"{V}/B2.bin", p + ".nano", p + ".rv", "600")
        for i, w in zip(ins, v[::2]):
            open(p + ".i", "wb").write(bytes(i)); g = nano(p + ".rv", p + ".i", p + ".o", "800")
            if g != w: return f"machine code on {i}: {g} for {w}", 0
    return None, len(s.order)
PLANTS = [("(\"fun\", repr(a), repr(ty), s", "(\"fun\", repr(a), s"),  # one copy for two types
    ("return f\"{base.replace(chr(39), '')}'{s.k}\"", "return base.replace(chr(39), '') if base in 'abkxyc' else f\"{base.replace(chr(39), '')}'{s.k}\""),  # names are not made new
    ("q = s.new(\"c\"); pre.append((q, e, t)); return (\"v\", q), t", "return e, t"),  # computed again at each use
    ("c = (\"call\", (\"v\", n), [a, b])", "c = (\"call\", (\"v\", n), [b, a])"),  # operands the wrong way round
    ("if k < s.at and (d, u) == (c, t)]", "if (d, u) == (c, t)]"),  # the last instance of all
    ("return s.need(L[-1]) if make else L[-1]", "return s.need(L[0]) if make else L[0]"),  # the first instance
    ("repr(ty), s.at, tuple", "repr(ty), tuple"),  # one copy of a `fun` for two places
    ("key = (n, repr([(f[1], [t for _, t in f[2]]) for f in fs]))", "key = (n, repr([[t for _, t in f[2]] for f in fs]))"),  # one copy for two functions
    ("return s.typed((\"call\", (\"v\", head), [c for c, _ in caught] + ", "return s.typed((\"call\", (\"v\", head), [c for c, _ in caught][::-1] + ")]  # caught values in the wrong order
if __name__ == "__main__":
    bad = 0; made = 0; t0 = 0
    for k, what, t in cases():
        try: r, n = check(what, t); assert k == "ok", what
        except F.No as e: r = None if k == "no" else f"refused: {e}"; n = 0; assert r or what.startswith(("no instance", "an instance behind")) or "error" not in lean((open(f"{O}/n.lean", "w").write(PRE + F.LIB + t), f"{O}/n.lean")[1]), what; print(f"{'BAD' if r else 'refused, as it should be:'} {what}: {e}")
        else: print(f"{'ok ' if not r else 'BAD'} {what}{': ' + r if r else f', {n} defs'}", flush=True)
        if "def tick" in t and not r: a, b = ticks(t); print(f"    tick: {a} times in Lean, {b} times in ours"); bad += a != b
        bad += bool(r)
    no = {}; ok = 0
    for i in range(N):
        t = Gen().prog()
        try: r, n = check("random", t)
        except F.No as e: no[re.sub(r"\b(f|loop)\d\b|Word.map|Buf.\w+", "..", str(e))] = no.get(re.sub(r"\b(f|loop)\d\b|Word.map|Buf.\w+", "..", str(e)), 0) + 1; continue
        except Refused as e: w = "nano: " + re.sub(r"^line \d+: ", "", str(e)); no[w] = no.get(w, 0) + 1; os.rename(f"{O}/p.nano", f"{O}/refused{i}.lean"); continue
        if r: bad += 1; open(f"{O}/bad{i}.lean", "w").write(t); print(f"BAD random {i}: {r}", flush=True)
        else: ok += 1; made += n
    print(f"random: {ok} programs with {made} defs: values and machine code equal; for {DEEP[0]} of them Lean's automatic proof ran too deep, the others are proved; refused: {no}", flush=True)
    src = open(f"{H}/funs.py").read()
    for a, b in PLANTS:
        assert src.count(a) == 1, a; exec(compile(src.replace(a, b), "planted", "exec"), F.__dict__); R.seed(SEED + "plant"); hit = None
        for what, t in [(w, t) for k, w, t in cases() if k == "ok"] + [("random", Gen().prog()) for _ in range(40)]:
            try: hit = check(what, t, False)[0] or ("tick" if "def tick" in t and len(set(ticks(t))) > 1 else None)
            except F.No: continue  # refused: no wrong answer
            except (AssertionError, KeyError, ValueError) as e: hit = f"stops: {type(e).__name__}"
            if hit: break
        print(("found   " if hit else "MISSED  ") + a[:90], "|", (hit or "")[:60].split("\n")[0], flush=True); bad += not hit
    def maps(lib): f = f"{O}/maps.lean"; open(f, "w").write(PRE + lib + open(f"{H}/maps.lean").read()); r = lean(f); return "error" not in r and "sorry" not in r and "does not depend on any axioms" in r and "'map_eq' depends on axioms: [propext]" in r, r
    exec(compile(src, "funs.py", "exec"), F.__dict__); k, r = maps(F.LIB); bad += not k; print("proved: nano's map and foldl are Lean's for every list" if k else "BAD maps.lean: " + r[:500])
    OLD = """def Buf.mapGo : Nat → (UInt64 → UInt64) → Buf → Buf → Buf
  | 0, _, _, o => o
  | _ + 1, _, [], o => o
  | n + 1, f, c :: t, o => Buf.mapGo n f t (bpush o (f c))
def Buf.map (f : UInt64 → UInt64) (b : Buf) : Buf := Buf.mapGo 65536 f b bnew
""" + F.LIB[F.LIB.index("def Buf.foldGo"):F.LIB.index("def Buf.map (")] + F.LIB[F.LIB.index("def Buf.foldl"):]
    k, r = maps(OLD); assert k or "error" in r, r; bad += k; print("MISSED  map with a loop count" if k else "found   map with a loop count of 65,536: the theorem fails")
    f = f"{O}/count.lean"; open(f, "w").write(PRE + OLD + "#eval (Buf.map id (List.replicate 65537 5)).length\n"); r = lean(f); assert r.strip() == "65536", r  # and it is a real difference, not only a proof that fails
    print("all good" if not bad else f"{bad} BAD"); sys.exit(bad > 0)
