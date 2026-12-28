#!/usr/bin/env bash
# prove_kraken.sh [KRAKEN]: checks kraken/Box.lean, the box around Kraken's x86-64 semantics, in Lean, half a minute. KRAKEN: a clone of AeneasVerif/kraken at the pinned commit, as in Testing/x86/README.md; default deps/kraken next to this repository. Nothing in it is changed; lake builds it in place.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); K=$(cd "${1:-$R/../deps/kraken}" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; export ELAN_TOOLCHAIN=$(cat "$R/lean-toolchain")
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ]; [ -z "$(git -C "$K" status --porcelain -uno)" ]
(cd "$K" && lake build Kraken.X64.Semantics) > "$W/kraken.log" 2>&1 & 
cd "$W"; { echo "namespace Box"; cat "$R/Nano/Main/Prelude.lean" "$H/nano/boxtables.lean" "$H/../cli/proofs/Common.lean" "$H"/proofs/lib/{Num,Place,Blocks}.lean "$H/proofs/boxtables.lean"; echo "end Box"; } > Tables.lean
{ printf 'import Kraken.X64.Semantics\nimport Tables\nnamespace Box\n'; cat "$H/kraken/Box.lean"; echo "end Box"; sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms Box.\1/p' "$H/kraken/Box.lean"; } > Box.lean
lean -DmaxRecDepth=100000 -Dlinter.all=false -o Tables.olean Tables.lean; wait $! || { tail -20 kraken.log; exit 1; }
LEAN_PATH=$W:$K/.lake/build/lib/lean lean -M 6000 -DmaxRecDepth=100000 -Dlinter.all=false Box.lean > out 2>&1 || { grep -A25 error out | head -60; echo "FAIL kraken/Box"; exit 1; }
n=$(grep -c '^theorem' "$H/kraken/Box.lean"); [ "$(grep -cE "^'.*' (depends on axioms|does not depend)" out)" = "$n" ] || { echo "FAIL: a theorem without its axioms"; exit 1; }
tr '\n' ' ' < out | grep -o 'depends on axioms: \[[^]]*' | sed 's/.*\[//' | tr -d ' ' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL: axioms"; exit 1; }
echo "proved kraken/Box: $n theorems"
