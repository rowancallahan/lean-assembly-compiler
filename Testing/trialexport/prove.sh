#!/bin/bash
# TRIAL: prove.sh gen|check USER.lean [WORKDIR]: runs ProofGen.lean on a program (needs `lake build ProofGen`). gen: also compiles the text
# with B2 and compares the RISC-V code on nanorun with Lean's `m` (50 inputs). Any failure is a non-zero exit.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); M=$1; U=$(readlink -f "$2"); N=$(basename "$U" .lean); W=${3:-$(mktemp -d)}; mkdir -p "$W"; W=$(readlink -f "$W")
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$H/lean-toolchain")}   # in a folder without lean-toolchain elan would take the machine's default Lean, or none
V=$H/../nano/v2self; export LEAN_PATH=${PGLIB:-$H/.lake/build/lib/lean}:$(lean --print-prefix)/lib/lean; cd "$W"; ulimit -v ${MEMKB:-12000000}
T=${NANOTEXT:-$U}; [ "$M" = gen ] && T=$W/$N
{ echo "import ProofGen"; echo "namespace NanoUser"; grep -v '^import ' "$U" || true; echo; echo "end NanoUser"; echo "namespace NanoUser"; echo "nano_prove $M \"$T\""; [ -z "${STATEMENT:-}" ] || echo nano_statement; } > "P_$N.lean"
timeout ${SECS:-300} lean --tstack=400000 -DElab.async=false -DmaxRecDepth=100000 -o "P_$N.olean" "P_$N.lean" > prove.log 2>&1 || { cat prove.log; echo "FAIL prove: exit"; exit 1; }
if grep -q "PANIC\|out of bounds" prove.log; then echo "FAIL prove: the tool panicked"; exit 1; fi
grep "nano_prove ok" prove.log
[ "$M" = gen ] && [ -z "${NORUN:-}" ] || exit 0
cc -O2 "$V/run/nanorun.c" -o nanorun
./nanorun "$V/B2.bin" "$N.nano" "$N.bin" 1024 > nr.log 2>&1 || { cat nr.log; echo "FAIL: B2 rejects the text"; exit 1; }
[ -s "$N.bin" ] || { echo "FAIL: B2 rejects the text"; exit 1; }
python3 -I - "$N" "$(sed -n 's/.*nano_prove ok: [^;]*; m = \([^;]*\);.*/\1/p' prove.log)" <<'P'
import subprocess, sys, random, os, re
n, mn = sys.argv[1:]; assert mn; random.seed(20261226)
ins = [[], [0], [7], [255] * 9, list(range(40))] + [[random.randrange(256) for _ in range(random.randrange(1, 60))] for _ in range(45)]
open('ev.lean', 'w').write(f'import P_{n}\n' + ''.join(f'#eval IO.println s!"OUT {{{mn} {i}}}"\n' for i in ins))
r = subprocess.run(['lean', '-j1', 'ev.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH='.:' + os.environ['LEAN_PATH'])); assert r.returncode == 0, 'lean ev.lean failed: ' + r.stdout[-300:] + r.stderr[-300:]
want = [eval(l) for l in re.findall(r'^OUT (\[[^\]]*\])', r.stdout, re.M)]; assert len(want) == len(ins)
nat = '; MODE nat' in open('prove.log').read(); stops = 0
for i, w in zip(ins, want):
    open('in', 'wb').write(bytes(i))
    if os.path.exists('out'): os.remove('out')
    st = int(re.search(r'status (-?\d+)', subprocess.run(['./nanorun', n + '.bin', 'in', 'out', '16'], capture_output=True, text=True, timeout=300).stderr)[1])
    if st == -12: assert nat and not os.path.exists('out'), (i, st, w); stops += 1; continue     # a number that does not fit (the stop fills a list until the memory is full)
    assert st == 0, (i, st, w)
    got = list(open('out', 'rb').read()); assert got == w, (i, got, w)
print(f'run: {len(ins)} inputs, RISC-V output = Lean output on {len(ins) - stops}, {stops} clean stops; e.g. {want[5]}')
P
