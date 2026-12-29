"""adv.py SEED SECONDS: valid programs changed in 1 to 3 sneaky places; what nano accepts must be accepted by Lean, with the same values."""
import json, os, random, re, subprocess, sys, time
seed, secs = int(sys.argv[1]), float(sys.argv[2]); BINS = sys.argv[3:] or ["optionbuild.x86", "memory.x86"]; R = random.Random(seed); D = f"w/{seed}"; os.makedirs(D, exist_ok=True)
SEEDS = json.load(open("corpus.json"))
for f in ("attacks", "attacks_strictgaps"):
    for b in open(f"../v2self/numrule/{f}.txt").read().split("\n====\n"):
        SEEDS.append(f"def h (a : UInt64) : UInt64 := a * 3\ndef g (a b : UInt64) : UInt64 :=\n{b}\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n")
LTOK = json.load(open("toks.json")); SHARE = json.load(open("share.json")); SEEDS += SHARE * 8
TOK = re.compile(r"--[^\n]*|[A-Za-z_@][A-Za-z_0-9'!?]*|[0-9]+|>>>|<<<|&&&|\|\|\||\^\^\^|:=|=>|==|!=|<=|>=|&&|\|\||\|>|<\||←|[ ]+|\n|.", re.S)
KW = set("def let match with if then else structure inductive where fun deriving some none true false put rd len bget bset bpush bnew bsize UInt64 UInt8 Nat Bool List Buf Option m".split())
TYPES = ["UInt64", "Nat", "UInt8", "Bool", "Buf", "Option UInt64", "List UInt8", "UInt64 × UInt64", "Option Nat", "Option Buf", "Int"]
NUM = ["0", "1", "2", "255", "256", "2097152", "4294967296", "9223372036854775808", "18446744073709551615", "18446744073709551616"]
RISKY = ["none", "some", "m", "rd", "a", "b", "x", "o", "n", "red", "mk", "S", "P", "Nat", "id", "fst", "val", "rec", "e", "this", "max", "min", "h", "succ", "zero", "default", "instHAdd", "UInt64", "toNat", "length", "get"]
OPS = [["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"], ["<", ">", "<=", ">=", "==", "!=", "=", "≤", "≥", "≠"], ["&&", "||", "∧", "∨"], ["=>", ":="], ["(", "[", "⟨", "{"], [")", "]", "⟩", "}"], ["|>", "<|"], [".", " "], [",", ";", " "], ["_", "n", "0"]]
def decls(s): return [d for d in re.split(r"(?m)^(?=def |structure |inductive |private |@\[)", s) if d.strip()]
def mutate(s):
    t = TOK.findall(s); ids = [i for i, x in enumerate(t) if re.match(r"[A-Za-z_]", x) and x not in KW]; names = sorted({t[i] for i in ids}); k = R.choice([*range(20), 18, 18, 19, 17, 17, 17, 6, 6, 6, 8, 8, 9, 13, 10])
    ty = [i for i, x in enumerate(t) if x in ("UInt64", "Nat", "UInt8", "Bool", "Buf", "Option")]; nums = [i for i, x in enumerate(t) if x.isdigit()]
    vis = [i for i, x in enumerate(t) if x.strip()]
    if k == 0 and ty: t[R.choice(ty)] = R.choice(TYPES)
    elif k == 1 and nums: t[R.choice(nums)] = R.choice(NUM + names)
    elif k == 2 and ids and len(names) > 1: t[R.choice(ids)] = R.choice(names)                          # another name of the program
    elif k == 3 and names:                                                                               # a name renamed everywhere
        a, b = R.choice(names), R.choice(RISKY + names); t = [b if x == a else x for x in t]
    elif k == 4 and vis: del t[R.choice(vis)]
    elif k == 5:
        c = [(i, g) for i in vis for g in OPS if t[i] in g]
        if c: i, g = R.choice(c); t[i] = R.choice(g)
    elif k == 6: d = decls(s); i = R.randrange(len(d)); d.insert(R.randrange(len(d) + 1), d[i] if R.random() < .3 else R.choice(decls(R.choice(SEEDS)))); return "".join(d)
    elif k == 7: d = decls(s); R.shuffle(d) if R.random() < .3 else d.insert(R.randrange(len(d)), d.pop(R.randrange(len(d)))); return "".join(d)
    elif k == 8:                                                                                         # a value from another program
        f = lambda q: [x for x in re.finditer(r":= ([^;\n{}]+)", q)]; a, b = f(s), f(R.choice(SEEDS))
        if a and b: a, b = R.choice(a), R.choice(b); return s[:a.start(1)] + b.group(1) + s[a.end(1):]
    elif k == 9:                                                                                         # a type written or left out at a let
        a = list(re.finditer(r"let ([a-z0-9']+)( : [^:=;\n]+)? :=", s))
        if a: a = R.choice(a); return s[:a.start()] + f"let {a.group(1)}{'' if a.group(2) else ' : ' + R.choice(TYPES + ['UInt64'] * 4)} :=" + s[a.end():]
    elif k == 10:                                                                                        # one more let in front: a second name, a shadow
        a = list(re.finditer(r"let ", s))
        if a and names: a = R.choice(a); return s[:a.start()] + f"let {R.choice(names + RISKY[:9])} := {R.choice(names)}; " + s[a.start():]
    elif k == 11:
        l = s.split("\n"); i, j = R.randrange(len(l)), R.randrange(len(l)); l[i], l[j] = l[j], l[i]; return "\n".join(l)
    elif k == 12: l = s.split("\n"); i = R.randrange(len(l)); l.insert(R.randrange(len(l)), l[i]); return "\n".join(l)
    elif k == 13:                                                                                        # wrapped: a match, an if or a let around a number or a name
        c = nums + ids
        if c:
            i = R.choice(c); x = t[i]; y = R.choice(names or ["1"])
            t[i] = R.choice([f"(let z := {x}; z)", f"(if {y} == {y} then {x} else {y})", f"(match {y} with | 0 => {x} | _ => {y})", f"({x} + 0)", f"({x} : {R.choice(TYPES)})", f"(id {x})", f"({x}, {y}).1", f"(some {x})", f"(fun q => q) {x}", f"(0 - {x})", f"(if {y} < {x} then {x} else 3 - 5)"])
    elif k == 14 and vis:                                                                                # layout: a line break or spaces moved
        i = R.randrange(len(t)); t[i] = R.choice(["\n", "\n  ", " ", "\n    ", " -- c\n", "/- c -/", ";"]) if not t[i].strip() else t[i]
    elif k == 15:
        a = list(re.finditer(r"(?m)^(structure|inductive)[^\n]*\n(  [^\n]*\n)+", s))
        if a: a = R.choice(a); return s[:a.end()].rstrip("\n") + R.choice([" deriving DecidableEq\n", " deriving BEq\n", " deriving Repr, DecidableEq\n", "\n  z : Nat\n", "\n  | zz (k : Nat)\n", "\n  | zz (k : Buf)\n", "\n"]) + s[a.end():]
    elif k == 18:                                                                                        # a space taken out, two tokens joined
        a = [i for i in range(1, len(t) - 1) if t[i].strip(" ") == "" and t[i]]
        if a: t[R.choice(a)] = ""
    elif k == 19 and vis: i = R.choice(vis); x = R.choice(LTOK); t[i] = R.choice([x, x + " ", x + t[i], t[i] + x, t[i] + " " + x])      # any token of Lean's table
    elif k == 17:                                                                                        # a list renamed, written or read once more
        a = list(re.finditer(r"let [a-z0-9]+ := ", s)); b = [x for x in re.findall(r"(?:bget|bset|bpush|bsize) ([a-z0-9]+)", s) if x != "bnew"]
        if a and b:
            a, x, y = R.choice(a), R.choice(b), R.choice(b)
            return s[:a.start()] + R.choice([f"let {y} := {x}; ", f"let zz := {x}; ", f"let {y} := bset {x} 0 77; ", f"let zz := bset {x} 0 77; ", f"let zz := bget {x} 0; ", f"let ({x}, zz) := ({y}, 1); ", f"let {y} := if 1 < 2 then {x} else {y}; "]) + s[a.start():]
    elif k == 16:                                                                                        # arguments exchanged
        a = list(re.finditer(r"\(([^(),]+) ([a-z0-9]+) ([a-z0-9]+)\)", s))
        if a: a = R.choice(a); return s[:a.start()] + f"({a.group(1)} {a.group(3)} {a.group(2)})" + s[a.end():]
    return "".join(t)
def comp(b, src): r = subprocess.run(["./shim", b], stdin=open(src, "rb"), capture_output=True); return r.stdout if r.returncode == 0 else b""
def nano(b, src):
    p = f"{D}/o"; open(p, "wb").close(); r = subprocess.run(["./nanorun", b, src, p, "1024"], capture_output=True, text=True); return open(p, "rb").read(), r.stderr
INP = [bytes(x) for x in ([], [0, 0], [1, 2, 3], [200, 7, 255, 0, 9], [5, 5, 5, 5, 5, 5])]
n = dict(tried=0, accepted=0, refused_by_lean=0, wrong_value=0, compared=0, slow=0, stops=0, differ=0); seen = set(); T = time.time(); pool = list(SEEDS); log = open(f"{D}/found.txt", "a")
while time.time() - T < secs:
    s = R.choice(pool)
    for _ in range(R.choice([1, 1, 1, 2, 2, 3])): s = mutate(s)
    if s in seen or len(s) > 4000 or "\0" in s: continue
    seen.add(s); n["tried"] += 1; f = f"{D}/p.nano"; open(f, "w").write(s); c = [comp(b, f) for b in BINS]
    if len(set(map(bool, c))) > 1: n["differ"] += 1
    if not any(c): continue
    n["accepted"] += 1; pool.append(s) if R.random() < .3 else 0                                       # what is accepted may be changed again
    lit = ", ".join("[" + ", ".join(map(str, i)) + "]" for i in INP); open(f"{D}/p.lean", "w").write("import Pre\n" + s + f"\n#eval [{lit}].map m\n")
    try: r = subprocess.run(["lean", "-j1", "-M", "3000", f"{D}/p.lean"], capture_output=True, text=True, timeout=20, env=dict(os.environ, LEAN_PATH="."))
    except subprocess.TimeoutExpired: n["slow"] += 1; continue
    k0 = s.count("\n") + 1; e = [l for l in r.stdout.split("\n") if ": error" in l and int(re.search(r"\.lean:(\d+):", l)[1]) <= k0]
    who = "+".join(w for w, x in zip(BINS, c) if x)
    if e or r.returncode not in (0, 1):
        if "deep recursion" in r.stderr or "deterministic) timeout" in r.stdout or "maximum recursion" in r.stdout or "excessive memory" in r.stdout: n["slow"] += 1; continue
        n["refused_by_lean"] += 1; KNOWN = re.search(r"[A-Za-z_0-9?!\']%|:=~|<-|(:=|\(|<\||\|>|,) *(=|≤|≥|≠|¬|∧|∨|structure|where|Option|inductive)( +[a-z0-9_]+)+ *=>", s) or not re.match(r"\s*(--[^\n]*\n\s*)*(def|structure|inductive|namespace|private|@|/-|open|end|set_option|section|variable|theorem|abbrev)", s); n["known"] = n.get("known", 0) + bool(KNOWN); KNOWN or print(f"##### LEAN REFUSES, accepted by {who}: {e[:2] or r.stderr[:200]}\n{s}", file=log, flush=True); continue
    v = re.findall(r"^\[\[.*\]\]$", r.stdout.replace("\n ", " "), re.M)
    if not v: n["slow"] += 1; continue
    want = json.loads(v[-1])
    for k, code in enumerate(c):
        if not code or k and code == c[0]: continue
        open(f"{D}/c", "wb").write(code)
        for i, w in zip(INP, want):
            open(f"{D}/i", "wb").write(i); g, err = nano(f"{D}/c", f"{D}/i")
            if "(ok" not in err: n["stops"] += 1; continue
            n["compared"] += 1
            if list(g) != w: n["wrong_value"] += 1; print(f"##### WRONG VALUE ({BINS[k]}) input {list(i)}: nano {list(g)[:20]}, Lean {w[:20]}\n{s}", file=log, flush=True); break
    if n["accepted"] % 50 == 0: print(n, flush=True)
print("END", n, flush=True)
