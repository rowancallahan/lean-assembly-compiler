#!/usr/bin/env python3
"""prec_fuzz.py DIR SEED N : operator precedence vs Lean.  N random unparenthesized chains `t op t op ...` over all ten
BIN operators (+ - * &&& ||| ^^^ / % <<< >>>, shift amounts: literals (also 64, 65, 2^64-1) and variables; x/0, x%0 included).  Each chain is compiled by B2 (RV)
and GA_arm (A64) and run on fixed inputs; Lean `#eval`s the same text.  Strict subset: when nano accepts, Lean must
accept and every value must agree.  DIR holds B2.bin, GA_arm.bin, shim_rv, shim_arm.  Exit 1 on any mismatch."""
import random, subprocess, sys, os, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D, SEED, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = random.Random(SEED)
OPS = ["+", "-", "*", "&&&", "|||", "^^^", "/", "%", "<<<", ">>>"]
INS = [(14, 4, 9), (100, 7, 3), (5, 0, 2), (0, 0, 0), (255, 1, 255), (200, 13, 0)]
def atom(): return R.choice(["a", "b", "c", "0", "1", "2", "3", "7", "255", "18446744073709551615"])
def chain():
    t = [R.choice(["a", "b", "c"])]
    for _ in range(R.randint(2, 5)):
        op = R.choice(OPS)
        t += [op, (str(R.randrange(64)) if R.random() < 0.4 else R.choice(["a", "b", "c", "0", "63", "64", "65", "18446744073709551615"]))
                  if op in ("<<<", ">>>") else "0" if op in "/%" and R.random() < 0.3 else atom()]
    return " ".join(t)
def nano(cc, arm, e):
    sh = f"{D}/shim_{'arm' if arm else 'rv'}"; qe = "qemu-aarch64" if arm else "qemu-riscv64"
    src = (f"def g ( a b c : UInt64 ) : UInt64 := {e}\n\n"
           "def w ( v : UInt64 ) : List UInt8 := put ( put ( put ( put ( put ( put ( put ( put [ ] v ) "
           "( v >>> 8 ) ) ( v >>> 16 ) ) ( v >>> 24 ) ) ( v >>> 32 ) ) ( v >>> 40 ) ) ( v >>> 48 ) ) ( v >>> 56 )\n\n"
           "def m ( x : List UInt8 ) : List UInt8 := w ( g ( rd x 0 ) ( rd x 1 ) ( rd x 2 ) )\n")
    code = RC.compiled([qe, sh, f"{D}/{cc}"], src.encode())
    if not code: return None
    fn = f"{D}/p_{'a' if arm else 'r'}.bin"; open(fn, "wb").write(code)
    return [int.from_bytes(RC.output([qe, sh, fn], bytes(i)), "little") for i in INS]
es = [chain() for _ in range(N)]
res = [(nano("B2.bin", False, e), nano("GA_arm.bin", True, e)) for e in es]
L = []
for k, e in enumerate(es):
    L += [f"def g{k} (a b c : UInt64) : UInt64 := {e}",
          f"#eval IO.println (\"R {k} \" ++ toString [{', '.join(f'g{k} {x} {y} {z}' for x, y, z in INS)}])"]
open(f"{D}/prec.lean", "w").write("\n".join(L) + "\n")
lp = subprocess.run(["lean", "-DmaxErrors=1000000", f"{D}/prec.lean"], capture_output=True, text=True)
lv = {int(m[0]): [int(v) for v in re.findall(r"\d+", m[1])] for m in re.findall(r"^R (\d+) (.*)$", lp.stdout, re.M)}
assert lv, lp.stdout[-2000:]
acc = bad = 0
for k, (e, (rv, a64)) in enumerate(zip(es, res)):
    if rv is None and a64 is None: continue
    acc += 1
    if rv != lv.get(k) or a64 != lv.get(k): bad += 1; print(f"MISMATCH {e}\n  rv {rv}\n  a64 {a64}\n  lean {lv.get(k)}")
print(f"prec_fuzz: {N} chains, Lean accepts {len(lv)}, nano accepts {acc}, mismatches {bad}")
assert 10 * acc >= 7 * len(lv), "nano accepts under 70 % of Lean's programs: the test covers little"
sys.exit(1 if bad else 0)
