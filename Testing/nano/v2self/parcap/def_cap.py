#!/usr/bin/env python3
"""DEF CAP regression, compiled compiler (B2.bin on nanorun): programs with 511, 512, 513, cap-1 and cap defs compile and run right,
cap+1 defs are rejected with empty output; a def with 249 locals compiles and runs right, 250 are rejected (Gen.lean, 250 words per def); the shared parameter-code list (4 * cap entries) is exact too.  The cap is read from Par1.lean.
usage: def_cap.py [WORKDIR]   (B2 = Testing/nano/v2self/B2.bin; about 30 s)"""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."); R = os.path.join(V, "../../..")
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
par1 = open(f"{R}/Nano/Parser/Par1.lean").read()
con = lambda d: int(re.search(rf"^def {d} : UInt64 := (\d+)$", par1, re.M)[1])
CAP, NPAR = con("d2"), con("d8")
subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{W}/nanorun"], check=True)

def run(code, inp, out):
    """nanorun; returns (status, output bytes)"""
    if os.path.exists(out): os.remove(out)
    p = subprocess.run([f"{W}/nanorun", code, inp, out], capture_output=True, text=True)
    if "nano: program refused" in p.stderr: return "refused", b""
    s = re.search(r"status (-?\d+)", p.stderr)
    assert s, p.stderr
    return int(s[1]), (open(out, "rb").read() if os.path.exists(out) else b"")

def out16(calls):  # nano text of `m`: the low 2 bytes of every value
    t = "[]"
    for c in calls: t = f"(put (put {t} ({c})) (({c}) >>> 8))"
    return f"def m (x : List UInt8) : List UInt8 := {t}\n"
le16 = lambda vs: b"".join((v & 0xffff).to_bytes(2, "little") for v in vs)

def flat(k):
    """k defs (m included), def i = its own constant plus a prim call; m calls the rows around the old cap 512 and the last ones"""
    n = k - 1; ids = sorted({i for i in (0, 1, 2, 9, 255, 510, 511, 512, 513, 517, 521, 522, 1023, 1024, n - 2, n - 1) if i < n})
    ds = "".join(f"def f{i} (x : List UInt8) (a : UInt64) : UInt64 := a * {i + 3} + rd x 0\n\n" for i in range(n))
    return ds + out16([f"f{i} x 7" for i in ids]), le16([7 * (i + 3) + 65 for i in ids])
def chain(k):
    """def i calls def i - 1: every callee id is used"""
    n = k - 1
    ds = "def f0 (a : UInt64) : UInt64 := a\n\n" + "".join(f"def f{i} (a : UInt64) : UInt64 := f{i-1} a + {i}\n\n" for i in range(1, n))
    return ds + out16([f"f{n-1} 5"]), le16([5 + n * (n - 1) // 2])
def loops(k):
    """fuel loops (self calls, CONTINUE) in every row"""
    n = k - 1
    ds = "".join(f"def g{i} : Nat → UInt64 → UInt64 → UInt64\n  | 0, i, a => a\n  | n + 1, i, a => if i == 0 then a else g{i} n (i - 1) (a + {i})\n\n" for i in range(n))
    ids = sorted({i for i in (0, 511, 512, 513, n - 1) if i < n})
    return ds + out16([f"g{i} 100 3 1" for i in ids]), le16([1 + 3 * i for i in ids])
def params(total):
    """`total` parameters over all defs (m has 1), 16 per def"""
    p, n = total - 1, 0; ds, last = "", 0
    while p:
        c = min(16, p); p -= c; last = c
        ds += f"def f{n} " + " ".join(f"(a{j} : UInt64)" for j in range(c)) + f" : UInt64 := a0 + a{c-1} * {n + 2}\n\n"; n += 1
    args = " ".join(str(j + 1) for j in range(last))
    return ds + out16([f"f{n-1} {args}"]), le16([1 + last * (n + 1)])

def frame(k):
    """one parameter, k lets, all used at the end"""
    return ("def g (a : UInt64) : UInt64 :=\n" + "".join(f"  let y{i} := a + {i}\n" for i in range(k)) + "  " + " + ".join(f"y{i}" for i in range(k)) + "\n\n"
        + out16(["g 5"])), le16([5 * k + k * (k - 1) // 2])

CASES = [(f"{f.__name__} {k} defs", f, k, k <= CAP) for f in (flat, chain, loops) for k in (511, 512, 513, CAP - 1, CAP, CAP + 1)]
CASES += [(f"{k} parameters", params, k, k <= NPAR) for k in (4096, 4097, NPAR - 1, NPAR, NPAR + 1)]
CASES += [(f"{k} locals", frame, k, k <= 249) for k in (248, 249, 250, 251)]
def case(i):
    name, f, k, acc = CASES[i]; src, want = f(k); b = f"{W}/c{i}"
    assert len(src) <= 2**20
    open(b + ".src", "w").write(src); open(b + ".in", "wb").write(b"A")
    st, code = run(f"{V}/B2.bin", b + ".src", b + ".bin")
    if not acc: return name, st == "refused" and code == b"", f"compiler status {st}, {len(code)} bytes (want refused, 0)"
    if not code: return name, False, f"rejected, compiler status {st}"
    st, got = run(b + ".bin", b + ".in", b + ".out")
    return name, st == 0 and got == want, f"compiled ({len(code)} bytes), status {st}, output {'as expected' if got == want else 'WRONG'}"
print(f"def cap {CAP}, parameter codes {NPAR}")
with ThreadPoolExecutor(os.cpu_count()) as ex: res = list(ex.map(case, range(len(CASES))))
for name, ok, msg in res: print(f"{'OK  ' if ok else 'FAIL'} {name}: {msg}")
bad = [r for r in res if not r[1]]
print(f"def_cap: {len(res) - len(bad)}/{len(res)} OK"); sys.exit(1 if bad else 0)
