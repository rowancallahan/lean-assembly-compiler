#!/usr/bin/env bash
# prove_kraken.sh [KRAKEN]: checks kraken/: the box around Kraken's x86-64 and AArch64 semantics, in Lean, half a minute. KRAKEN: a clone of AeneasVerif/kraken at the pinned commit, as in Testing/x86/README.md; default deps/kraken next to this repository. Nothing in it is changed; lake builds it in place.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); K=$(cd "${1:-$R/../deps/kraken}" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; export ELAN_TOOLCHAIN=$(cat "$R/lean-toolchain")
[ "$(git -C "$K" rev-parse HEAD)" = 0ed346cb96b11324208bfecc55392edd8e5a25c7 ]; [ -z "$(git -C "$K" status --porcelain -uno)" ]
(cd "$K" && lake build Kraken.X64.Semantics Kraken.AArch64.Semantics) > "$W/kraken.log" 2>&1 & 
cd "$W"; { echo "namespace Box"; cat "$R/Nano/Main/Prelude.lean" "$H/nano/boxtables.lean" "$H/../cli/proofs/Common.lean" "$H"/proofs/lib/{Num,Place,Blocks,Words}.lean "$H/proofs/boxtables.lean"; echo "end Box"; } > Tables.lean
lean -DmaxRecDepth=100000 -Dlinter.all=false -o Tables.olean Tables.lean; wait $! || { tail -20 kraken.log; exit 1; }
one() { a=$1; shift; { printf 'import Kraken.%s.Semantics\nimport Tables\nnamespace Box.%s\nopen Kraken hiding MachineState Effects\nopen Kraken.%s\n' "$1" "$a" "$1"; shift; cat "$@"; echo "end Box.$a"; cat "$@" | sed -n "s/^theorem \([A-Za-z0-9_]*\).*/#print axioms Box.$a.\1/p"; } > "$a.lean"
  LEAN_PATH=$W:$K/.lake/build/lib/lean lean -M 6000 -DmaxRecDepth=100000 -Dlinter.all=false "$a.lean" > "$a.out" 2>&1 || { grep -A25 error "$a.out" | head -60; echo "FAIL $a"; return 1; }
  n=$(grep -c '^#print axioms' "$a.lean"); [ "$(grep -cE "^'.*' (depends on axioms|does not depend)" "$a.out")" = "$n" ] || { echo "FAIL $a: a theorem without its axioms"; return 1; }
  tr '\n' ' ' < "$a.out" | grep -o 'depends on axioms: \[[^]]*' | sed 's/.*\[//' | tr -d ' ' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $a: axioms"; return 1; }
  echo "proved kraken/$a: $n theorems"; }
L=$H/kraken; one X64 X64 "$L"/{Memory,X64,Run,X64Runs}.lean & one Arm AArch64 "$L"/{ArmTables,Memory,Arm,Run,ArmRuns}.lean; wait $!
