#!/bin/bash
# NAT-TRIAL: nprove.sh USER.lean [WORKDIR]: NatGen makes the nano text and the proof; B2 compiles it. Any failure is a non-zero exit.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); U=$(readlink -f "$1"); N=$(basename "$U" .lean); W=${2:-$(mktemp -d)}; mkdir -p "$W"; W=$(readlink -f "$W")
export LEAN_PATH=$H/.lake/build/lib/lean; cd "$W"; ulimit -v ${MEMKB:-12000000}
{ echo "import NatGen"; echo "namespace NanoUser"; grep -v '^import ' "$U" || true; echo; echo "end NanoUser"; echo "namespace NanoUser"; echo "nat_prove \"$W/$N\""; } > "P_$N.lean"
timeout ${SECS:-300} lean --tstack=400000 -DElab.async=false -DmaxRecDepth=100000 -o "P_$N.olean" "P_$N.lean" > "$N.prove" 2>&1 || { cat "$N.prove"; echo "FAIL prove $N"; exit 1; }
if grep -q "PANIC\|out of bounds" "$N.prove"; then echo "FAIL prove: the tool panicked"; exit 1; fi
grep "nat_prove ok" "$N.prove"
"$H/nr.sh" "$W/$N.nano"
