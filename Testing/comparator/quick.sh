#!/usr/bin/env bash
# quick.sh DIR MODULE THEOREM... : a second opinion on these theorems of a built package, in the time of an export.
# DIR: where `lake env` knows MODULE.  DOPPIO: checker/bin/doppio of github.com/leanprover/doppio.
# It says that the proofs are right, NOT that the statements are the ones you want: that is release_check.sh. sorry, and axioms that are not Lean's own (Sail's externs!), are declined: status 2.
set -euo pipefail
: "${DOPPIO:?the program checker/bin/doppio}"; echo "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa  $DOPPIO" | sha256sum -c --quiet     # the file that the theorem Doppio.sound names
cd "$1"; M=$2; shift 2; [ $# -gt 0 ]; F=$(mktemp); trap 'rm "$F"' EXIT
lake env "$(lean --print-prefix)/bin/leanexport" "$M" -- "$@" > "$F"
# leanexport ends with 0 for a name that does not exist: so count the theorems
[ "$(grep -c '"thm":' "$F")" -ge $# ] || { echo "BAD  fewer theorems in the export than asked for"; exit 1; }
r=0; "$DOPPIO" "$F" || r=$?; case $r in 0) echo "ok   doppio accepts $*";; 1) echo "BAD  doppio rejects";; 2) echo "no   doppio declines: sorry, another axiom, or too long a number";; *) echo "no   doppio gives no verdict ($r)";; esac; exit $r
