#!/usr/bin/env bash
# plant.sh BUILT OUT [N] : damaged copies of the prototype (BUILT: a directory made by build.sh); the random tests must report each mistake.  Exit 1 if one is missed.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); B=$(cd "$1" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); N=${3:-600}; F=0
plant() { # NAME MODE FILE OLD NEW
  rm -rf "$O/$1"; cp -r "$B" "$O/$1"; python3 - "$O/$1/$3" "$4" "$5" <<'P'
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, f"the mistake no longer fits: {a}"; open(p, "w").write(s.replace(a, b))
P
  (cd "$O/$1" && lake build check > build.log 2>&1) || { grep -A8 error "$O/$1/build.log" | head -20; exit 1; }
  local l; l=$(SHOW=0 python3 "$H/fuzz_nat.py" "$O/$1/.lake/build/bin/check" "$O/$1/f" 77 "${6:-$N}" $2 || true); echo "$1: ${l#*wrong accepts}" | sed 's/: /: wrong accepts/'
  [[ $l =~ wrong\ accepts\ ([0-9]+),\ wrong\ values\ ([0-9]+) ]] && [ $((BASH_REMATCH[1] + BASH_REMATCH[2])) -ge 3 ] || { echo "FAIL: $1 is not found"; F=1; }
}
plant default_is_uint64 "" NatPass.lean '| .num | .ar => .nt | .um' '| .num | .ar => .uw | .um'   # rule 3
plant no_order order NatPass.lean 'if ev then none else some .um' 'some .um'                          # rule 2
plant open_block order NatPass.lean '  | .prim p _ => some (.k (primInfo p).2.2)
  | _ => none' '  | .prim p _ => some (.k (primInfo p).2.2)
  | .letE false l _ v b => do inf ds ((l, .sh (← inf ds bs v).dflt) :: bs) b
  | _ => none' $((N * 4))                                                                                        # rule 5
plant mixes "" NatPass.lean 'if sh = s ∧ w = s.width' 'if ParNat.er sh = ParNat.er s ∧ w = s.width'          # rule 4
plant sub_below_zero "" NatSem.lean 'ck (a.toNat - b.toNat)' '.ok (if a < b then 1 else a - b)'   # not a - b mod 2^64: a loop would run that often
plant mul_wraps "" NatSem.lean 'ck (a.toNat * b.toNat)' '.ok (a * b)'
plant gt_swapped "" NatSem.lean 'if c = 5 then (if y < x' 'if c = 5 then (if x < y'
[ $F = 0 ] && echo "plant: OK" || { echo "plant: FAILED"; exit 1; }
