#!/usr/bin/env bash
# strictgaps/run.sh [OUTDIR] : the STRICT_GAPS probes (Testing/notes/STRICT_GAPS.md) against REAL Lean.  UNPROVEN test glue.
# For every probes/*.lean: nano (B2.bin under run/nanorun.c; accepted = non-empty code) and Lean (`lean` on
# Nano/Main/Prelude.lean + the file; accepted = exit 0, no error).  For a probe nano accepts, its compiled code on the
# fixed inputs against Lean's `#eval m`.  Exit 1 on
#   VIOLATION   nano accepts a text Lean rejects,
#   MISCOMPILE  an accepted program's output differs from Lean's,
#   CHANGED     a verdict differs from expected.txt (`name nano lean`; UPDATE=1 rewrites it, violations still fail).
# a-f: numeral defaulting (NumSpec DEFAULT EVENTS, mixIte); g: def names (NameSpec).  B2=path: another compiler.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../../../.." && pwd); cd "$R"
export PATH=$HOME/.elan/bin:$PATH
O=${1:-$(mktemp -d)}; mkdir -p "$O"; O=$(cd "$O" && pwd)
cc -O2 Testing/nano/v2self/run/nanorun.c -o "$O/nanorun"
exec python3 - "$O" "${B2:-$R/Testing/nano/v2self/B2.bin}" "$D" "${UPDATE:-0}" <<'PY'
import glob, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
O, B2, D, UPD = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] == "1"
PRE = open("Nano/Main/Prelude.lean").read()
INPUTS = [[], [0], [1, 2, 3], [0, 5, 7, 9, 11, 13, 15, 17], [255, 254, 253, 252, 251, 250, 249, 248], [3, 1, 4, 1, 5, 9, 2, 6, 5, 3]]
for k, inp in enumerate(INPUTS): open(f"{O}/in{k}", "wb").write(bytes(inp))
def lean(path):
    p = subprocess.run(["lean", path], capture_output=True, text=True, timeout=600)
    out = p.stdout + p.stderr
    return p.returncode == 0 and "error" not in out, out
def one(path):
    n = os.path.basename(path)[:-5]; d = f"{O}/w/{n}"; os.makedirs(d, exist_ok=True)
    src = open(path).read()
    c = subprocess.run([f"{O}/nanorun", B2, path, f"{d}/code.bin", "1024"], capture_output=True, text=True, timeout=600)
    assert c.returncode in (0, 4), (path, c.returncode, c.stderr)   # 4: refused
    acc = os.path.getsize(f"{d}/code.bin") > 0
    open(f"{d}/plain.lean", "w").write(PRE + "\n" + src)
    ok, out = lean(f"{d}/plain.lean"); open(f"{d}/lean.out", "w").write(out)
    if not (acc and ok): return n, acc, ok, []
    ev = "".join(f'#eval IO.println ("PROBEOUT {k} " ++ String.intercalate " " ((m ({inp} : List UInt8)).map fun b => toString b.toNat))\n'
                 for k, inp in enumerate(INPUTS))
    open(f"{d}/eval.lean", "w").write(PRE + "\n" + src + "\n" + ev)
    ok2, out2 = lean(f"{d}/eval.lean"); assert ok2, (path, out2)
    ref = {int(k): [int(b) for b in vs.split()] for k, vs in re.findall(r"^PROBEOUT (\d+) ?(.*)$", out2, re.M)}
    bad = []
    for k in range(len(INPUTS)):
        r = subprocess.run([f"{O}/nanorun", f"{d}/code.bin", f"{O}/in{k}", f"{d}/out{k}", "1024"], capture_output=True, text=True, timeout=600)
        assert r.returncode == 0, (path, k, r.returncode, r.stderr)
        got = list(open(f"{d}/out{k}", "rb").read()) if os.path.exists(f"{d}/out{k}") else []
        if got != ref[k]: bad.append((INPUTS[k], got, ref[k]))
    return n, acc, ok, bad
files = sorted(glob.glob(f"{D}/probes/*.lean")); assert files
with ThreadPoolExecutor(os.cpu_count()) as ex: res = list(ex.map(one, files))
V = lambda b: "acc" if b else "rej"
rows = [f"{n} {V(a)} {V(l)}" for n, a, l, _ in res]
viol = [n for n, a, l, _ in res if a and not l]
mis = [(n, b) for n, a, l, b in res if b]
if UPD: open(f"{D}/expected.txt", "w").write("\n".join(rows) + "\n")
exp = open(f"{D}/expected.txt").read().split("\n")[:-1]
chg = sorted(set(rows) ^ set(exp))
print(f"strictgaps: {len(res)} probes; nano accepts {sum(a for _, a, _, _ in res)}, Lean accepts {sum(l for _, _, l, _ in res)}; "
      f"both {sum(a and l for _, a, l, _ in res)}, Lean only (narrow) {sum(l and not a for _, a, l, _ in res)}, neither {sum(not a and not l for _, a, l, _ in res)}")
for n in viol: print("VIOLATION", n)
for n, b in mis: print("MISCOMPILE", n, b[:2])
for l in chg: print("CHANGED", l)
sys.exit(1 if viol or mis or chg else 0)
PY
