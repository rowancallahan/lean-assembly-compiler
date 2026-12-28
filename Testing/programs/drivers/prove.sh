#!/usr/bin/env bash
# prove.sh [NANODIR [NAME ..]]: checks proofs/NAME.lean for every nano/NAME.lean: nano's prelude + the program as it is compiled + the proof, in Lean. Fails on an error, a `sorry` or an axiom beyond Lean's three. All in parallel.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=${1:-$H/nano}; shift || true; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; export ELAN_TOOLCHAIN=$(cat "$H/../../../lean-toolchain")
one() { t=$1; f=$W/$t.lean; p=$H/proofs/$t.lean; { cat "$H/../../../Nano/Main/Prelude.lean" "$T/$t.lean" "$H/../cli/proofs/Common.lean" $(sed -n "s/^-- uses: //p" "$p" | tr " " "\n" | sed "s|.*|$H/proofs/lib/&.lean|") "$p"; sed -n 's/^theorem \([A-Za-z0-9_'"'"'.]*\).*/#print axioms \1/p' "$p"; } > "$f"
  lean -M 6000 -DwarningAsError=false -Dlinter.all=false -DmaxRecDepth=100000 "$f" > "$f.out" 2>&1 || { grep -A25 'error' "$f.out" | head -${L:-60}; echo "FAIL $t"; return 1; }
  ! grep -qE "sorry" "$f.out" || { echo "FAIL $t: sorry"; return 1; }
  [ "$(grep -cE "^'.*' (depends on axioms|does not depend)" "$f.out")" = "$(grep -c '^theorem' "$p")" ] || { echo "FAIL $t: a theorem without its axioms"; return 1; }
  tr '\n' ' ' < "$f.out" | grep -o 'depends on axioms: \[[^]]*' | sed 's/.*\[//' | tr -d ' ' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $t: axioms"; return 1; }
  echo "proved $t: $(grep -c '^theorem' "$p") theorems"; }
export -f one; export H W T
[ $# -gt 0 ] || set -- $(cd "$T" && ls *.lean | sed 's/\.lean$//')
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
