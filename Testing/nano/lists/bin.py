#!/usr/bin/env python3
"""bin.py FREE W N SEED: programs with list patterns as MACHINE CODE against Lean (FREE: the folder of Testing/nano/memory/free/build.py).  UNPROVEN test glue.
1. programs/: up to 1 MiB of input, nanorun with 1 GiB, against the same text compiled by Lean (up to 1000 bytes) and a model in Python.  2. cases.txt and N programs of fuzz.py on the inputs of both.py.
Counted: wrong accepts, wrong values, OUT OF MEMORY, COMPILED WITHOUT FREES (`strict` refuses what `new` takes); each must be 0."""
import collections, functools, glob, itertools, os, random, re, resource, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor
import both, fuzz
F, W, N, SEED = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); H = both.H; os.makedirs(W, exist_ok=True); C = collections.Counter(); BAD = []
def cap(): resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))
def nano(p, t): r = subprocess.run([F + "/" + p], input=t.encode(), capture_output=True, preexec_fn=cap); assert r.returncode == 0, (p, r.returncode, r.stderr[-300:]); return r.stdout
def run(code, inp, out, mb):
    if os.path.exists(out): os.remove(out)
    e = subprocess.run([F + "/nanorun", code, inp, out, str(mb)], capture_output=True, text=True, timeout=300).stderr; m = re.search(r"status (-?\d+) ", e); assert m, (code, e)
    return m[1], open(out, "rb").read() if m[1] == "0" else b""
def comp(i, t):
    c = nano("new", t)
    if c and nano("strict", t) != c: C["COMPILED WITHOUT FREES"] += 1; BAD.append(("COMPILED WITHOUT FREES", i))
    if c: open(f"{W}/{i}.bin", "wb").write(c)
    return bool(c)
def after(x):
    k = best = 0; last = 256
    for i, b in enumerate(x):
        k = k + 1 if b == last else 1; last = b
        if len(x) - i - 1 > 5: best = max(best, k)
    return bytes([best & 255])
# what each program gives on 1 MiB (Lean's `put` copies the list, so its own program would need hours there)
MODEL = {"after": after, "sum": lambda x: (sum(x) & 0xFFFFFF).to_bytes(3, "little") + (functools.reduce(lambda a, b: a * 31 + b & 2 ** 64 - 1, x, 7) & 0xFFFFFF).to_bytes(3, "little"),
         "wc": lambda x: b"%d %d %d" % (x.count(10), len([1 for k, _ in itertools.groupby(x, lambda c: c <= 32) if not k]), len(x)), "upper": lambda x: bytes(c - 32 if 97 <= c <= 122 else c for c in x),
         "cksum": lambda x: b"%08x\n" % zlib.crc32(x), "uniq": lambda x: (lambda o: o + (sum(o) & 65535).to_bytes(2, "little"))(bytes(k for k, _ in itertools.groupby(x)))}
def big():
    ps = sorted(glob.glob(H + "/programs/*.lean")); assert len(ps) > 4; s = both.P; r = random.Random(SEED)
    for p in ps: s += f"namespace {os.path.basename(p)[:-5]}\n{open(p).read()}\nend {os.path.basename(p)[:-5]}\n"
    s += "def main (a : List String) : IO Unit := do\n  let x := (← IO.FS.readBinFile a[1]!).toList\n  let f := match a[0]! with " + " ".join(f'| "{os.path.basename(p)[:-5]}" => {os.path.basename(p)[:-5]}.m' for p in ps) + " | _ => panic! \"name\"\n  (← IO.getStdout).write (ByteArray.mk (f x).toArray)\n"
    open(W + "/big.lean", "w").write(s); sh = lambda *a: subprocess.run(a, check=True); sh("lean", "--root=" + W, W + "/big.lean", "-c", W + "/big.c"); sh("leanc", "-O2", W + "/big.c", "-o", W + "/big")
    for n in (0, 1, 2, 9, 1000, 2 ** 20): open(f"{W}/in{n}", "wb").write(bytes(r.choice(b"ab \nZz\x00\xff") for _ in range(n)))
    def one(p):
        k = os.path.basename(p)[:-5]; assert comp(k, open(p).read()), ("nano refuses", p); res = []
        for n in (0, 1, 2, 9, 1000, 2 ** 20):
            a = run(f"{W}/{k}.bin", f"{W}/in{n}", f"{W}/{k}.out", 1024); w = MODEL[k](open(f"{W}/in{n}", "rb").read())
            if n <= 1000: l = subprocess.run([W + "/big", k, f"{W}/in{n}"], capture_output=True); assert l.returncode == 0 and l.stdout == w, (k, n, "Lean and the model", l.stdout[:20], w[:20])
            res.append("same" if a[0] == "0" and a[1] == w else "OUT OF MEMORY" if a[0] == "-12" else "WRONG VALUE")
            if res[-1] != "same": BAD.append((res[-1], k, n, a[0], a[1][:20], w[:20]))
        return res
    with ThreadPoolExecutor(3) as e:
        for res in e.map(one, ps): C.update("programs: " + s for s in res)
def small(name, T):
    for k, a in enumerate(both.INP): open(f"{W}/s{k}", "wb").write(bytes(a))
    def one(it):
        i, t = it; i = f"{name}{i}"
        if not comp(i, t): return None
        return [run(f"{W}/{i}.bin", f"{W}/s{k}", f"{W}/{i}.out", 1024) for k in range(len(both.INP))]
    with ThreadPoolExecutor(4) as e: A = list(e.map(one, enumerate(T)))
    for i, (a, (b, _)) in enumerate(zip(A, both.lean(f"{W}/{name}", T))):
        v = a and ";".join(" ".join(map(str, o)) for _, o in a)
        s = "both refuse" if a is None and b is None else "refused, valid" if a is None else "WRONG ACCEPT" if b is None else "OUT OF MEMORY" if any(q == "-12" for q, _ in a) else "same" if v == b else "WRONG VALUE"
        C[name + ": " + s] += 1
        if s.isupper(): open(f"{W}/{name}{i}.lean", "w").write(T[i]); BAD.append((s, f"{W}/{name}{i}.lean", v and v[:60], b and b[:60]))
if __name__ == "__main__":
    big(); small("cases", both.cases(H + "/cases.txt")[1]); fuzz.R.seed(SEED); small("fuzz", fuzz.programs(N)[0])
    for k in sorted(C): print(f"  {k:32}{C[k]}")
    for b in BAD[:20]: print(*b)
    assert C["cases: same"] > 40 and C["fuzz: same"] * 8 > N, "too few accepted"; print(f"lists on the binary: {N} random programs, seed {SEED}, bad {len(BAD)}"); sys.exit(1 if BAD else 0)
