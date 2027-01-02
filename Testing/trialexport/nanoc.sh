#!/bin/bash
# TRIAL: nanoc.sh USER.lean [OUTDIR]: one command from a Lean file with `m : List UInt8 → List UInt8` to nano text, RISC-V / ARM / x86-64 code,
# the theorem about that text, and a report (OUTDIR/report.txt). Any failure is a non-zero exit. Env: INPUTS (default 50), SECS, MEMKB.
# The code files are made by RUNNING nano's compiler (B2.bin, and the two translators compiled by it) on the C interpreter nanorun: that run is
# not part of any proof (Testing/nano/v2self/run/README.md). ARM code is run on qemu-aarch64 (or qemu-aarch64-static) and x86-64 code natively; where
# the host cannot, the report says so. If nano's compiler refuses the text, the report says why, and the exit code is 3: a theorem, but no program.
set -euo pipefail
[ $# -ge 1 ] || { echo "usage: nanoc.sh USER.lean [OUTDIR]" >&2; exit 2; }
H=$(cd "$(dirname "$0")" && pwd); U=$(readlink -f "$1"); N=$(basename "$U" .lean); O=${2:-$PWD/$N.nanoc}; mkdir -p "$O"; O=$(readlink -f "$O"); V=$H/../nano/v2self
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$H/lean-toolchain")}   # in a folder without lean-toolchain elan would take the machine's default Lean, or none
[ -f "$H/.lake/build/lib/lean/ProofGen.olean" ] || (cd "$H" && lake build ProofGen)
# the translators (RISC-V code -> ARM / x86-64 code), compiled once by B2; the key is the hash of all their inputs
K=$(cat "$V/B2.bin" "$V/run/nanorun.c" "$V"/run/shim/shim_{arm,x86}.c "$V/native_arm/build_jarm.py" "$V/native_x86/build_jx86.py" "$H/../../Nano/Codegen/JArm.lean" "$H/../x86/X86K/JX86.lean" | sha256sum | cut -c1-16)
B=$H/.lake/nanoc/$K
if [ ! -f "$B/done" ]; then
  mkdir -p "$B"; cc -O2 "$V/run/nanorun.c" -o "$B/nanorun"
  python3 -I - "$V" "$B" <<'P'
import sys, re                        # the two build scripts, writing into the cache instead of their own folders
v, b = sys.argv[1:]
for p in ('native_arm/build_jarm.py', 'native_x86/build_jx86.py'):
    s = open(f'{v}/{p}').read(); s, n = re.subn(r'(?m)^d = .*$', f'd = {b!r}', s); assert n == 1
    exec(compile(s, p, 'exec'), {'__file__': f'{v}/{p}', '__name__': 'build'})
P
  for t in jarm jx86; do "$B/nanorun" "$V/B2.bin" "$B/${t}_input.txt" "$B/${t}_rv.bin" 1024 > "$B/$t.log" 2>&1; [ -s "$B/${t}_rv.bin" ]; done
  if [ "$(uname -m)" = x86_64 ]; then cc -O2 "$V/run/shim/shim_x86.c" -o "$B/shim_x86"; fi
  if command -v aarch64-linux-gnu-gcc > /dev/null; then aarch64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_arm.c" -o "$B/shim_arm"; fi
  touch "$B/done"
fi
STATEMENT=1 NORUN=1 "$H/prove.sh" gen "$U" "$O" > "$O/prove.out" || { cat "$O/prove.out" >&2; echo "nanoc: no theorem for $1" >&2; exit 1; }
cd "$O"
rm -f ./*.bin report.txt
if ! "$B/nanorun" "$V/B2.bin" "$N.nano" "$N.rv64.bin" 1024 > rv.log 2>&1 || [ ! -s "$N.rv64.bin" ]; then
  WHY=$(python3 "$H/why.py" "$N.nano" "$B/nanorun" "$B"); rm -f ./*.bin
  python3 -I "$H/report.py" "$H" "$O" "$N" "$B" "$U" 0 "$WHY"; echo "nanoc: NO CODE for $1: $WHY" >&2; exit 3
fi
"$B/nanorun" "$B/jarm_rv.bin" "$N.rv64.bin" "$N.arm64.bin" 1024 > arm.log 2>&1; [ -s "$N.arm64.bin" ] || { echo "nanoc: the ARM translator rejects the code" >&2; exit 1; }
"$B/nanorun" "$B/jx86_rv.bin" "$N.rv64.bin" "$N.x86_64.bin" 1024 > x86.log 2>&1; [ -s "$N.x86_64.bin" ] || { echo "nanoc: the x86-64 translator rejects the code" >&2; exit 1; }
python3 -I "$H/report.py" "$H" "$O" "$N" "$B" "$U" "${INPUTS:-50}" ""
