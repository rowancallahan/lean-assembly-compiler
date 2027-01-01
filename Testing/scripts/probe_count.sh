#!/usr/bin/env bash
# probe_count.sh [OUTDIR] : how many of the probe programs under Testing/nano/probeset/ nano compiles, against Lean.
# UNPROVEN test glue (Testing/notes/PROBES.md). For every probe:
#   nano   B2.bin (run by run/nanorun.c) on the exact file; accepted = non-empty code.
#   Lean   `lean` on Nano/Main/Prelude.lean + the exact file; accepted = exit 0 and no error.
#   run    for every probe nano accepts: the compiled code (nanorun) on the fixed INPUTS below against Lean's `#eval m`.
# Prints one row per bucket and writes OUTDIR/verdicts.txt (`bucket/name nano lean run`). Exit 1 on any
#   VIOLATION  nano accepts a program Lean rejects (nano's language must be a subset of Lean's), or
#   MISCOMPILE an accepted program's output differs from Lean's (or it traps, or Lean cannot evaluate `m`).
# A rejection is never a failure: the counts are the measurement. With the committed baseline
# (Testing/nano/probeset/baseline.txt, made on green 52b8f82f) it also lists the probes gained and lost.
#   FAST=1             the small buckets in full + every 4th narrow probe (about a quarter of the time)
#   B2=path            another compiler binary (default Testing/nano/v2self/B2.bin)
#   UPDATE_BASELINE=1  rewrite the baseline from this (full) run
# Needs: cc, python3, lean (elan, the repo's toolchain). No lake build, no QEMU.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd); cd "$R"
export PATH=$HOME/.elan/bin:$PATH
O=${1:-$(mktemp -d)}; mkdir -p "$O"; O=$(cd "$O" && pwd)
cc -O2 Testing/nano/v2self/run/nanorun.c -o "$O/nanorun"
lean --version > "$O/lean.version"
exec python3 - "$O" "${B2:-$R/Testing/nano/v2self/B2.bin}" "${FAST:-0}" "${UPDATE_BASELINE:-0}" <<'PY'
import glob, os, re, subprocess, sys
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
O, B2, FAST, UPD = sys.argv[1], sys.argv[2], sys.argv[3] == "1", sys.argv[4] == "1"
assert not (FAST and UPD), "the baseline is the full run"
P = "Testing/nano/probeset"; NR = f"{O}/nanorun"; BASE = f"{P}/baseline.txt"
PRE = open("Nano/Main/Prelude.lean").read()
WORK = "1024"  # MiB of work memory, as run/shim/shim_rv.c (QEMU) gives; nanorun's default 512 is too little for B2 on a
               # 5-line `match` program (feature/match_scalar: out of work memory at 400, fine at 800)
INPUTS = [[], [0], [1], [2, 1], [1, 2, 3], [0, 5, 7], [1, 0, 0], [16, 3, 200], [7, 64, 1], [99, 100, 5], [0, 0, 0, 0],
          [255, 254, 253, 252], [3, 1, 4, 1, 5, 9, 2, 6], [4, 65, 67, 71, 84, 65, 67, 71, 84],
          [4, 65, 67, 71, 84, 65, 67, 84, 84, 71], [(i * 37 + 11) % 256 for i in range(12)]]  # all short: narrow/p417 doubles its work per input byte
for k, inp in enumerate(INPUTS): open(f"{O}/in{k}", "wb").write(bytes(inp))

probes = []  # (bucket, name, path)
for b in ["book", "book_u64", "feature", "ksw"]:
    fs = sorted(glob.glob(f"{P}/{b}/*.lean")); assert fs, b
    probes += [(b, os.path.basename(f)[:-5], f) for f in fs]
fs = sorted(glob.glob("Testing/nano/v2self/examples/*.lean")); assert fs
probes += [("examples", os.path.basename(f)[:-5], f) for f in fs]
cls = [l.split() for l in open(f"{P}/narrow/classes.txt")]
assert len(cls) == len(glob.glob(f"{P}/narrow/*.lean")) == 432
probes += [(f"narrow:{c}", n, f"{P}/narrow/{n}.lean") for i, (n, c) in enumerate(cls) if not FAST or i % 4 == 0]
assert len({(b, n) for b, n, _ in probes}) == len(probes)

def lean(path):
    p = subprocess.run(["lean", path], capture_output=True, text=True, timeout=1800)
    out = p.stdout + p.stderr
    return p.returncode == 0 and "error" not in out, out

def one(a):
    i, (b, n, path) = a; d = f"{O}/w/{i}"; os.makedirs(d)
    src = open(path, newline="").read()
    c = subprocess.run([NR, B2, path, f"{d}/code.bin", WORK], capture_output=True, text=True, timeout=1800)
    assert c.returncode in (0, 4), (path, c.returncode, c.stderr)  # 4: refused; the compiler never traps or runs out of memory
    acc = os.path.getsize(f"{d}/code.bin") > 0
    open(f"{d}/plain.lean", "w", newline="").write(PRE + "\n" + src)
    if not acc:
        ok, out = lean(f"{d}/plain.lean"); open(f"{d}/lean.out", "w").write(out)
        return (b, n, acc, ok, "-")
    got = []                                                       # per input: bytes, or "RESOURCE" / "TRAP"
    for k in range(len(INPUTS)):
        r = subprocess.run([NR, f"{d}/code.bin", f"{O}/in{k}", f"{d}/out{k}", WORK], capture_output=True, text=True, timeout=1800)
        assert r.returncode in (0, 1, 3), (path, k, r.returncode, r.stderr)
        if r.returncode == 0: got.append(list(open(f"{d}/out{k}", "rb").read()) if os.path.exists(f"{d}/out{k}") else [])
        else: got.append("RESOURCE" if r.returncode == 1 else "TRAP")   # 1: out of work memory / buffer capacity (a limit, not a wrong answer)
    ev = "".join(f'#eval IO.println ("PROBEOUT {k} " ++ String.intercalate " " ((m ({inp} : List UInt8)).map fun b => toString b.toNat))\n'
                 for k, inp in enumerate(INPUTS))
    open(f"{d}/eval.lean", "w", newline="").write(PRE + "\n" + src + "\n" + ev)
    ok, out = lean(f"{d}/eval.lean"); open(f"{d}/lean.out", "w").write(out)
    if not ok:
        ok2, out2 = lean(f"{d}/plain.lean"); open(f"{d}/lean_plain.out", "w").write(out2)
        return (b, n, acc, ok2, "EVALFAIL" if ok2 else "-")
    ref = {int(k): [int(v) for v in vs.split()] for k, vs in re.findall(r"^PROBEOUT (\d+) ?(.*)$", out, re.M)}
    assert sorted(ref) == list(range(len(INPUTS))), (path, sorted(ref))
    bad = [k for k in range(len(INPUTS)) if got[k] != "RESOURCE" and got[k] != ref[k]]
    if bad: open(f"{d}/mismatch.txt", "w").write("".join(f"input {INPUTS[k]}\n  nano {got[k]}\n  lean {ref[k]}\n" for k in bad))
    lim = sum(1 for g in got if g == "RESOURCE")
    return (b, n, acc, ok, f"MISMATCH:{','.join(map(str, bad))}" if bad else f"same:{len(INPUTS) - lim}/{len(INPUTS)}")

os.makedirs(f"{O}/w")
with ThreadPoolExecutor(os.cpu_count()) as ex: rows = list(ex.map(one, enumerate(probes)))
yn = lambda v: "acc" if v else "rej"
lines = [f"{b}/{n} nano:{yn(a)} lean:{yn(l)} {r}\n" for b, n, a, l, r in rows]
open(f"{O}/verdicts.txt", "w").write("".join(lines))

T = OrderedDict()
def bump(key, a, l, r):
    t = T.setdefault(key, dict(n=0, acc=0, lean=0, gap=0, both=0, viol=0, run=0, mis=0))
    t["n"] += 1; t["acc"] += a; t["lean"] += l; t["gap"] += (not a) and l; t["both"] += (not a) and (not l)
    t["viol"] += a and not l; t["run"] += r.startswith("same"); t["mis"] += r.startswith(("MISMATCH", "EVALFAIL"))
for b, n, a, l, r in rows:
    bump(b, a, l, r)
    if b.startswith("narrow:"): bump("narrow (all classes)", a, l, r)
    bump("TOTAL", a, l, r)
keys = [k for k in T if not k.startswith("narrow") and k != "TOTAL"] + ["narrow (all classes)"] + sorted(k for k in T if k.startswith("narrow:")) + ["TOTAL"]
print(f"probe_count ({'FAST' if FAST else 'full'}): {len(rows)} probes, compiler {os.path.relpath(B2)}, {open(f'{O}/lean.version').read().strip()}")
print("| bucket | probes | nano accepts | Lean accepts | nano rejects, Lean accepts | both reject | VIOLATION (nano acc, Lean rej) | run = Lean | MISCOMPILE |")
print("|---|---|---|---|---|---|---|---|---|")
for k in keys:
    t = T[k]; print(f"| {k} | {t['n']} | {t['acc']} | {t['lean']} | {t['gap']} | {t['both']} | {t['viol']} | {t['run']} | {t['mis']} |")
lim = [(b, n, r) for b, n, a, l, r in rows if r.startswith("same") and r.split(":")[1].split("/")[0] != str(len(INPUTS))]
if lim: print("resource limit on some inputs (not compared there):", " ".join(f"{b}/{n}({r[5:]})" for b, n, r in lim))

if UPD: open(BASE, "w").write("".join(lines)); print("baseline rewritten:", BASE)
if os.path.exists(BASE):
    old = {l.split()[0]: l.split()[1] for l in open(BASE)}
    new = {l.split()[0]: l.split()[1] for l in lines}
    assert set(new) <= set(old), ("probes not in the baseline (UPDATE_BASELINE=1):", sorted(set(new) - set(old))[:5])
    g = sorted(k for k in new if new[k] == "nano:acc" and old[k] == "nano:rej"); x = sorted(k for k in new if new[k] == "nano:rej" and old[k] == "nano:acc")
    print(f"against the baseline ({BASE}): gained {len(g)}, lost {len(x)}")
    if g: print("  gained:", " ".join(g))
    if x: print("  lost:", " ".join(x))
viol = [f"{b}/{n}" for b, n, a, l, r in rows if a and not l]
mis = [f"{b}/{n}({r})" for b, n, a, l, r in rows if r.startswith(("MISMATCH", "EVALFAIL"))]
if viol: print("VIOLATION (nano accepts, Lean rejects):", " ".join(viol))
if mis: print("MISCOMPILE (output differs from Lean's; see w/*/mismatch.txt in", O + "):", " ".join(mis))
t = T["TOTAL"]
print(f"probe_count: nano accepts {t['acc']}/{t['n']}, Lean accepts {t['lean']}/{t['n']}; violations {len(viol)}, miscompiles {len(mis)}; {t['run']} accepted programs ran = Lean on {len(INPUTS)} inputs")
sys.exit(1 if viol or mis else 0)
PY
