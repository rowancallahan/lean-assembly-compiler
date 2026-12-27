#!/bin/bash
# TRIAL PROTOTYPE: run.sh USER.lean [WORKDIR]: user's Lean file → leanexport → ReadExport → nano text → B2 (RISC-V code) → nanorun,
# compared with Lean's own `m` on fixed inputs. Needs lean 4.35.0-rc3 (leanexport is part of it), cc, and
# `lake build Nano.Expr.DecSpec Nano.Main.Prelude` here.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$H/../..; U=$(readlink -f "$1"); N=$(basename "$U" .lean); W=${2:-$(mktemp -d)}; mkdir -p "$W"; W=$(readlink -f "$W")
L=$(lean --print-prefix)/lib/lean; O=$H/.lake/build/lib/lean; V=$R/Testing/nano/v2self
cd "$W"
DEFS=$(sed -n 's/^def \([^ ]*\).*/\1/p' "$U")
{ cat "$U"; for d in $DEFS; do echo "theorem ${d}_force : True := by have := @$d.eq_def; trivial"; done; } > "$N.lean"
LEAN_PATH=$W:$O:$L lean -o "$N.olean" "$N.lean"
LEAN_PATH=$W:$O:$L leanexport "$N" -- m $(for d in $DEFS; do echo "$d.eq_def"; done) > "$N.ndjson"
echo "export: $(wc -c < "$N.ndjson") bytes, $(wc -l < "$N.ndjson") records"
LEAN_PATH=$O:$L lean --run "$H/ReadExport.lean" "$N.ndjson" "$N.nano" "${N}Table.lean" "${N}Table"
if [ -f "$H/${N}Table.lean" ]; then cmp "${N}Table.lean" "$H/${N}Table.lean" && echo "table = the checked-in ${N}Table.lean"; fi
cc -O2 "$V/run/nanorun.c" -o nanorun
./nanorun "$V/B2.bin" "$N.nano" "$N.bin" 1024 > nr.log 2>&1 || { cat nr.log; exit 1; }
[ -s "$N.bin" ] || { echo "FAIL: B2 rejects the text"; exit 1; }
echo "RISC-V code: $(wc -c < "$N.bin") bytes"
LP=$W:$O:$L python3 -I - "$N" <<'P'
import subprocess, sys, random, os
n = sys.argv[1]; random.seed(20261226)
ins = [[], [0], [7], [255] * 9, list(range(40))] + [[random.randrange(256) for _ in range(random.randrange(1, 60))] for _ in range(45)]
open('ev.lean', 'w').write(f'import {n}\n' + ''.join(f'#eval m {i}\n' for i in ins))
r = subprocess.run(['lean', 'ev.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=os.environ['LP'])); assert r.returncode == 0, r.stdout
want = [eval(l) for l in r.stdout.replace(',\n', ',').splitlines()]; assert len(want) == len(ins)
for i, w in zip(ins, want):
    open('in', 'wb').write(bytes(i))
    if os.path.exists('out'): os.remove('out')
    subprocess.run(['./nanorun', n + '.bin', 'in', 'out'], capture_output=True, check=True)
    got = list(open('out', 'rb').read()); assert got == w, (i, got, w)
print(f'run: {len(ins)} inputs, RISC-V output = Lean output on all; e.g. m {ins[5][:6]}.. = {want[5]}')
P
