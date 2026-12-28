#!/usr/bin/env bash
# prove.sh [TOOL ..]: checks proofs/TOOL.lean: nano's prelude + the tool's own source, as it is compiled + the proof, in Lean. Fails on an error, a `sorry` or an axiom beyond Lean's three. Tools run in parallel.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; export ELAN_TOOLCHAIN=$(cat "$H/../../../lean-toolchain")
[ $# -gt 0 ] || set -- $(cd "$H/tools" && ls *.lean | sed 's/\.lean$//')
one() { t=$1; f=$W/$t.lean; { cat "$H/../../../Nano/Main/Prelude.lean" "$H/tools/$t.lean" "$H/proofs/Common.lean" $(sed -n "s/^-- uses: //p" "$H/proofs/$t.lean" | tr " " "\n" | sed "s|.*|$H/proofs/&.lean|") "$H/proofs/$t.lean"; sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms \1/p' "$H/proofs/$t.lean"; } > "$f"
  lean -DwarningAsError=false -Dlinter.all=false -DmaxRecDepth=100000 "$f" > "$f.out" 2>&1 || { grep -A25 'error' "$f.out" | head -${L:-60}; echo "FAIL $t"; return 1; }
  ! grep -qE "sorry" "$f.out" || { echo "FAIL $t: sorry"; return 1; }
  grep -o 'depends on axioms: \[.*' "$f.out" | tr -d ' ' | sed 's/.*\[//; s/\]//' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $t: axioms"; return 1; }
  echo "proved $t: $(grep -c '^theorem' "$H/proofs/$t.lean") theorems"; }
export -f one; export H W
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
