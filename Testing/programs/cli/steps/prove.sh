#!/usr/bin/env bash
# prove.sh [TOOL ..]: checks the proofs of `Claim` (Claim.lean) in Lean: the whole tool with its proof, then in the namespace Step the step, Claim.lean, Lemmas.lean and TOOL_proof.lean. Fails on an error, a `sorry`, an axiom beyond Lean's three, or if `claim` is not a proof of `Claim`.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); export ELAN_TOOLCHAIN=$(cat "$H/../../../../lean-toolchain"); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
[ $# -gt 0 ] || set -- $(cd "$H" && ls *_proof.lean | sed 's/_proof\.lean$//')
for t; do f=$W/$t.lean
  { "$H/../prove.sh" --text "$t"; echo "namespace Step"; cat "$H/Step.lean" "$H/$t.lean" "$H/Claim.lean" "$H/Lemmas.lean" "$H/${t}_proof.lean"; printf 'example : Claim := claim\n#print axioms claim\nend Step\n'; } > "$f"
  lean -DwarningAsError=false -Dlinter.all=false -DmaxRecDepth=100000 "$f" > "$f.out" 2>&1 || { grep -A${A:-40} error "$f.out" | head -${L:-80}; echo "FAIL $t"; exit 1; }
  ! grep -q sorry "$f.out"
  tr '\n' ' ' < "$f.out" | grep -o "'Step.claim' depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr -d ' ' | tr , '\n' > "$W/ax"; [ -s "$W/ax" ]; ! grep -vxE 'propext|Classical.choice|Quot.sound' "$W/ax"
  echo "proved $t: Claim"
done
