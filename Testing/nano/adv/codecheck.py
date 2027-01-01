#!/usr/bin/env python3
"""codecheck.py WHY.tsv OUT.tsv : the checks of the code generator (class `code` of why.tsv) that no attack meets, now with the ORDINARY right programs: the sets of expr/terms.py full (examples, kernels, probes, nanogen, feat_fuzz, nat3, the compiler's own source ..),
the command line tools, the drivers' programs, all programs of Testing/, long and deep ones (nanobig, arm/fuzz/gen, fuzz_arith, pargen).  Per check: `code` = the broken compiler makes other code for a program (then the set, its number, how many programs, and `value` if an output on five inputs differs, too),
`met` = the case occurs, but the code stays the same, `never` = in no program: dead code or a gap.  After prep.sh and cmall.py's files; `cc -O2 many.c -o many`."""
import collections, glob, json, os, random, re, subprocess, sys, tempfile
os.environ["MS"] = "4000"   # the compiler's own source takes 0.35 s
import cmall as X, reach as Y
from judge import H, W, value
from multiprocessing import Pool
T = os.path.abspath(H + "/../.."); V = T + "/nano/v2self"
def collect():
    P = collections.OrderedDict(); n = 20261229
    def add(s, t): P.setdefault(t if isinstance(t, str) else t.decode(), s)
    f = T + "/nano/expr/terms.py"; s = open(f).read(); i = s.index("\n# programs that are valid Lean and refused on purpose"); d = tempfile.mkdtemp(); av, sys.argv = sys.argv, ["terms.py", "full", d]; ns = {"__file__": f, "__name__": "terms"}; exec(compile(s[:i], f, "exec"), ns); sys.argv = av
    for a, _, t in ns["P"]: add(a, t)
    for k in ("cli/tools", "drivers/nano"):
        for f in sorted(glob.glob(f"{T}/programs/{k}/*.lean")): t = open(f).read(); add(k, "".join(open(f"{T}/programs/{k.split('/')[0]}/lib/{l}.lean").read() for x in re.findall(r"^-- lib: (.*)$", t, re.M) for l in x.split()) + t)
    for f in subprocess.run(["git", "ls-files", T], capture_output=True, text=True, check=True, cwd=T).stdout.split("\n"):
        if f.endswith((".lean", ".txt", ".nano", ".src")) and "/adv/" not in f and os.path.getsize(f"{T}/{f}" if not f.startswith("/") else f) < 1000000:
            t = open(f"{T}/{f}").read()
            for b in re.split(r"(?m)^(?:== .*|====)\n", t):
                if re.search(r"\bdef\s+m\b", b): add("files", b)
    for t in ("jx86_input", "self_X_input"): add("compilers", open(f"{V}/native_x86/{t}.txt").read())
    for a, m in (("pargen", []), ("pargen own", ["own"])):
        subprocess.run([sys.executable, V + "/fuzz/pargen.py", f"{d}/{a}", "800", str(n), *m], check=True, stdout=subprocess.DEVNULL); [add(a, open(f).read()) for f in sorted(glob.glob(f"{d}/{a}/p*.txt"))]
    sys.path[:0] = [V + "/fuzz", V + "/arm/fuzz"]; import nanobig, gen, fuzz_arith as fa; R = random.Random(n)
    for i in range(60): add("nanobig", nanobig.program(R))
    for i in range(300): add("calls", gen.gen(n + i))
    for i in range(400): add("arith", fa.program_src([fa.gen_expr(R, R.randint(1, 5), ["w0", "w1"] + [f"t{j}" for j in range(q)]) for q in range(R.randint(1, 4))]))
    return P
def one(a):
    k, w, l = a; m = X.C[k]; x, op, y = m.groups(); f = f"{W}/q{os.getpid()}"; assert m[0] == l[2]
    def build(c, pre=""):
        t = X.SRC[:m.start()] + f"if {c} then" + X.SRC[m.end():]; i = 0 if t.startswith("def ") else t.index("\ndef ") + 1; t = t[:i] + pre + t[i:]
        rv = subprocess.run([H + "/shim", H + "/cur.x86"], input=t.encode(), capture_output=True, check=True).stdout; assert len(rv) > 1000, l; open(f, "wb").write(subprocess.run([H + "/shim", H + "/jxself.x86"], input=rv, capture_output=True, check=True).stdout)
    build(f"{x} {'==' if w == 'true' else '<'} {x}"); R = X.many(f, f"{W}/ord.pack", 0); D = [i for i, (r, g) in enumerate(zip(R, GOOD)) if r != g]
    if D:
        for i in D[:20]:
            if R[i] == 1: return [*l, "code", NAMES[i], i, len(D), "the compiler stops"]
            if R[i] and X.val(f, TEXT[i]) != value(subprocess.run([H + "/shim", H + "/cur.x86"], input=TEXT[i].encode(), capture_output=True).stdout): return [*l, "code", NAMES[i], i, len(D), "value"]
        return [*l, "code", NAMES[D[0]], D[0], len(D), "refused" if not R[D[0]] else ""]
    a, b = ("1", "zz9 1152921504606846976 1") if w == "true" else ("zz9 1152921504606846976 1", "0"); os.environ["MS"] = "1500"; build(f"(if {x} {op} {y} then {a} else {b}) == 1", Y.LOOP); i = Y.first(f, f"{W}/ord.pack"); os.environ["MS"] = "4000"
    return [*l, "never" if i is None else "met", *(["", "", 0, ""] if i is None else [NAMES[i], i, 0, ""])]
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); P = collect(); T0 = list(P); X.pack(f"{W}/all.pack", T0); G = X.many(H + "/cur.x86", f"{W}/all.pack", 0) if len(T0) < 2 else X.many(H + "/cur.x86", f"{W}/all.pack", 1000)
    TEXT = [t for t, g in zip(T0, G) if g > 1]; NAMES = [P[t] for t in TEXT]; GOOD = [g for g in G if g > 1]; X.pack(f"{W}/ord.pack", TEXT); print(len(T0), "programs, accepted", len(TEXT), dict(collections.Counter(NAMES)), "stopped", [P[t] for t, g in zip(T0, G) if g == 1], flush=True)
    A = [l.rstrip("\n").split("\t") for l in open("cmall_before.tsv")]; Q = collections.defaultdict(list)
    for i, x in enumerate(A): Q[tuple(x[:4])].append(i // 2)
    J = [(Q[tuple(l[:4])].pop(0), l[3], l[:4]) for l in (l.rstrip("\n").split("\t") for l in open(sys.argv[1])) if l[4] == "code"]; print(len(J), "checks", flush=True)
    with Pool(int(os.environ.get("J", 4))) as p, open(sys.argv[2], "w") as g:
        for r in p.imap(one, J): g.write("\t".join(map(str, r)) + "\n"); g.flush()
    print(collections.Counter(l.split("\t")[4] for l in open(sys.argv[2])))
