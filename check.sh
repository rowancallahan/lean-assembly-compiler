#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUTDIR [NANO]: checks every Lean file: spec/ and, where they exist, proofs/. NANO: a worktree of nano at its fixed commit (default ../nano). Stops at the first mistake, a `sorry`, or an axiom beyond Lean's three. Files that did not change are not checked again.
set -euo pipefail
cd "$(dirname "$0")"; N=$(cd "${2:-../nano}" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd); export LEAN_PATH=$O
fresh=; one() { local s=$O/$1.lean      # once a file is new, everything after it is checked again
  if [ -z "$fresh" ] && [ -s "$O/$1.olean" ] && cmp -s "$s.new" "$s"; then rm "$s.new"; return; fi
  fresh=1; rm -f "$O/$1.olean"; mv "$s.new" "$s"; { cat "$s"; sed -n 's/^theorem \([A-Za-z0-9_'"'"'.]*\).*/#print axioms \1/p' "${2:-/dev/null}"; } > "$O/$1.ax.lean"
  (cd "$O" && lean -M 8000 -Dlinter.all=false -DmaxRecDepth=100000 -o "$1.tmp" "$1.ax.lean") > "$O/$1.out" 2>&1 || { head -${L:-60} "$O/$1.out"; echo "FAIL $1"; exit 1; }
  ! grep -q sorry "$O/$1.out" || { echo "FAIL $1: sorry"; exit 1; }
  tr '\n' ' ' < "$O/$1.out" | { grep -o 'depends on axioms: \[[^]]*' || true; } | sed 's/.*\[//' | tr -d ' ' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $1: axioms"; exit 1; }
  mv "$O/$1.tmp" "$O/$1.olean"; echo "ok $1$([ -z "${2:-}" ] || echo ": $(grep -c '^theorem' "$2") theorems")"; }
./spec/tools.sh "$N" > "$O/Tools.lean.new"; one Tools
for f in spec/Session.lean $(cat proofs/order 2> /dev/null || true); do n=$(basename "$f" .lean); cp "$f" "$O/$n.lean.new"; one "$n" "$f"; done
