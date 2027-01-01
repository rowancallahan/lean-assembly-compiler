#!/usr/bin/env bash
# prove.sh [TOOL ..]: checks proofs/TOOL.lean: nano's prelude + the tool's own source, as it is compiled + the proof, in Lean. Fails on an error, a `sorry` or an axiom beyond Lean's three. Tools run in parallel.
# prove.sh --text TOOL: prints that file. prove.sh --spec TOOL: the same, but nothing behind the shared proof file that has `spec`, if one has it.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) ELAN_TOOLCHAIN=$(cat "$(dirname "$0")/../../../lean-toolchain")
# the shared proof files that FILE uses, each after those it uses itself
uses() { local u; for u in $(sed -n 's/^-- uses: //p' "$1"); do uses "$H/proofs/$u.lean"; echo "$u"; done; }
text() { cat "$H/../../../Nano/Main/Prelude.lean"; local T="$H/tools/$1.lean"; [ -f "$T" ] || T="$H/unproved/$1.lean"
  for l in $(sed -n 's/^-- lib: //p' "$T"); do cat "$H/lib/$l.lean"; done
  cat "$T"; for l in $(sed -n 's/^-- lib: //p' "$H/proofs/$1.lean"); do cat "$H/lib/$l.lean"; done  # pieces that only the proof speaks of
  cat "$H/proofs/Common.lean"; for u in $(uses "$H/proofs/$1.lean" | awk '!s[$0]++'); do cat "$H/proofs/$u.lean"; [ -z "${2:-}" ] || ! grep -q '^def spec ' "$H/proofs/$u.lean" || return 0; done; cat "$H/proofs/$1.lean"; }
if [ "${1:-}" = --text ]; then text "$2"; exit; fi
if [ "${1:-}" = --spec ]; then text "$2" spec; exit; fi
export W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
[ $# -gt 0 ] || set -- $(cd "$H/tools" && ls *.lean | sed 's/\.lean$//')
one() { t=$1; f=$W/$t.lean; { text "$t"; sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms \1/p' "$H/proofs/$t.lean"; } > "$f"
  lean -DwarningAsError=false -Dlinter.all=false -DmaxRecDepth=100000 "$f" > "$f.out" 2>&1 || { grep -A${A:-60} 'error' "$f.out" | head -${L:-60}; echo "FAIL $t"; return 1; }
  ! grep -qE "sorry" "$f.out" || { echo "FAIL $t: sorry"; return 1; }
  tr '\n' ' ' < "$f.out" | grep -o 'depends on axioms: \[[^]]*\]' | tr -d ' ' | sed 's/.*\[//; s/\]//' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $t: axioms"; return 1; }
  grep -q "^theorem" "$H/proofs/$t.lean" || { echo "FAIL $t: there is no proof yet"; return 1; }
  echo "proved $t: $(grep -c '^theorem' "$H/proofs/$t.lean") theorems"; }
export -f one text uses
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
