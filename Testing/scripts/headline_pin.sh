#!/usr/bin/env bash
# headline_pin.sh [--pin] "LAKE" MODULE[,MODULE..] THEOREM.. : the elaborated STATEMENT of each theorem must be the one pinned in Testing/scripts/headline_statements.txt.
# Why: `#print axioms` and leanchecker do not see a new hypothesis (`(h : False)` makes any theorem provable without an axiom).
# Per theorem: a hash of the type as a term (it also sees implicit arguments), then the type with full names.  Run in the package of LAKE (Main/ or the root).
# Limit: a changed DEFINITION behind a statement is not seen (Spec/ is frozen by spec_check.sh; for the rest read the diff).
# --pin rewrites the blocks of these theorems: only after an approved change of a statement.
set -euo pipefail
P=0; [ "$1" != --pin ] || { P=1; shift; }
F=$(cd "$(dirname "$0")" && pwd)/headline_statements.txt; L=$1 M=$2; shift 2; [ $# -gt 0 ] || { echo "headline_pin: no theorem given"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
{ echo "import Lean.Elab.Command"; for m in ${M//,/ }; do echo "import $m"; done
  for o in "pp.fullNames true" "pp.funBinderTypes true" "pp.piBinderTypes true" "pp.deepTerms true" "pp.maxSteps 1000000"; do echo "set_option $o"; done; echo "open Lean Meta Elab Command in"; echo "run_cmd liftTermElabM do"
  echo "  for n in [$(printf '`%s, ' "$@" | sed 's/, $//')] do"
  cat <<'LEAN'
    let some (.thmInfo c) := (← getEnv).find? n | throwError "{n} is not a theorem"
    let f ← ppExpr c.type
    IO.println s!"## {n} {c.type.hash}\n{f.pretty 150}"
LEAN
} > "$T/Pin.lean"
$L env lean "$T/Pin.lean" > "$T/now.txt" || { cat "$T/now.txt"; echo "headline_pin: the statements of $M cannot be printed"; exit 1; }
python3 - "$P" "$F" "$T/now.txt" "$@" <<'PY'
import os, re, sys
pin, f, now, names = sys.argv[1] == "1", sys.argv[2], sys.argv[3], sys.argv[4:]
def blocks(t): return {b.split(" ", 1)[0]: b.rstrip("\n") for b in re.split(r"^## ", t, flags=re.M)[1:]}
n = blocks(open(now).read()); assert list(n) == names, f"printed {list(n)}, asked for {names}"
o = blocks(open(f).read()) if os.path.exists(f) else {}
if pin:
    o.update(n); open(f, "w").write("The headline theorems and their companions, as Lean elaborates them (headline_pin.sh).  Change only with the owner's approval.\n\n" + "".join(f"## {o[k]}\n\n" for k in sorted(o)))
    print(f"pinned {len(n)} statements"); sys.exit()
bad = [k for k in names if o.get(k) != n[k]]
for k in bad: print(f"STATEMENT CHANGED {k}\n--- pinned\n{o.get(k, '(none)')}\n--- now\n{n[k]}")
if bad: print(f"headline_pin: {len(bad)} of {len(names)} statements are not the pinned ones: {' '.join(bad)}"); sys.exit(1)
print(f"headline_pin: {len(names)} statements as pinned")
PY
