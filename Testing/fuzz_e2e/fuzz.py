#!/usr/bin/env python3
"""fuzz.py SEED0 N [NIN=3]: programs SEED0..SEED0+N-1, each on NIN inputs. nano (B2 under nanorun [+ qemu-riscv64]) vs real Lean 4.34.1
(import Nano.Main.Prelude, #eval m input) byte-for-byte. Prints mismatches; writes work/ files. UNPROVEN glue.
env: LEAN, LP (olean dir), NR, B2, J (parallel), QRV=1 also run RV code on real qemu-riscv64 (shim_rv), ARM=1 sample GA_arm under qemu-aarch64"""
import os, re, sys, random, subprocess, tempfile, collections, json
from multiprocessing import Pool
from nano import *
import gen
E = os.environ
LEAN = E.get("LEAN", "/root/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"); LP = E.get("LP", "/tmp/claude-0/ol")
W = E.get("WORK", "/tmp/claude-0/work")
def lean_batch(items):
    """items: [(id, src, [inputs])] -> {(id, k): 'ok:hex' | 'err:msg'}"""
    t = tempfile.mkdtemp(dir=W); s = "import Nano.Main.Prelude\n"
    for pid, src, ins in items:
        s += f"namespace P{pid}\n{src}\nend P{pid}\n"
        for k, inp in enumerate(ins):
            s += f'#eval IO.println "@@{pid}.{k}"\n#eval P{pid}.m [{", ".join(map(str, inp))}]\n'
    open(f"{t}/b.lean", "w").write(s)
    r = subprocess.run([LEAN, f"{t}/b.lean"], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=LP), timeout=1800)
    out = {}; cur = None
    for ln in (r.stdout + r.stderr).split("\n"):
        m = re.match(r"@@(\d+)\.(\d+)$", ln)
        if m: cur = (int(m[1]), int(m[2])); out[cur] = "none"; continue
        m = re.match(r"\[([0-9, ]*)\]$", ln)
        if m and cur: out[cur] = "ok:" + bytes(int(v) for v in m[1].split(",") if v.strip()).hex(); continue
        if "error" in ln:
            mm = re.search(r"P(\d+)\.lean|b\.lean:(\d+)", ln)
            out.setdefault(("err", ln.split("error")[0].split(":")[1] if ":" in ln else "?"), ln)
    return out, r.stdout + r.stderr, s
def nano_one(args):
    pid, src, ins = args
    res = {}
    with tempfile.TemporaryDirectory(dir=W) as t:
        c = compile_rv(src, t)
        if not c: return pid, "REJ", {}
        for k, inp in enumerate(ins):
            st, o = run_rv(c, inp, t); r = (st, o.hex())
            if E.get("QRV"):
                rc, o2 = run_qemu_rv(c, inp, t)
                if o2 != o: r = (st, o.hex(), "QEMU-DIFF", o2.hex())
            res[k] = r
    return pid, "ACC", res
def main():
    s0, N = int(sys.argv[1]), int(sys.argv[2]); nin = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    os.makedirs(W, exist_ok=True)
    progs = []
    for sd in range(s0, s0 + N):
        R = random.Random(sd * 7919); progs.append((sd, gen.program(sd), [gen.rinput(R) for _ in range(nin)]))
    with Pool(int(E.get("J", "4"))) as p: nr = {pid: (st, res) for pid, st, res in p.imap_unordered(nano_one, progs, chunksize=1)}
    acc = [pr for pr in progs if nr[pr[0]][0] == "ACC"]
    C = collections.Counter(); bad = []
    C["programs"] = N; C["nano_rejects"] = N - len(acc)
    for i in range(0, len(acc), 40):
        lo, txt, _ = lean_batch(acc[i:i+40])
        for pid, src, ins in acc[i:i+40]:
            for k, inp in enumerate(ins):
                n = nr[pid][1][k]; l = lo.get((pid, k))
                if l is None or l == "none":
                    C["lean_rejects"] += 1; bad.append(("LEAN-REJECT", pid, k, src, inp, n, txt[:300])); continue
                if len(n) > 2: C["QEMU-DIFF"] += 1; bad.append(("QEMU-DIFF", pid, k, src, inp, n, l)); continue
                st, h = n
                if st in (-1, -2): C[f"nano_status{st}"] += 1; continue
                if st == 1: h = ""     # ok with empty output
                if "ok:" + h == l: C["same"] += 1
                else: C["MISMATCH"] += 1; bad.append(("MISMATCH", pid, k, src, inp, n, l))
    print(dict(C))
    for b in bad[:int(E.get("SHOW", "5"))]: print(json.dumps(b)[:1500])
    json.dump(bad, open(f"{W}/bad_{s0}.json", "w"))
main()
