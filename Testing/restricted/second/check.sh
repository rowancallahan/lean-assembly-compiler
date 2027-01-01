#!/usr/bin/env bash
# check.sh THEOREM...: a second checker (Doppio) over the box. About 1 minute, after `lake build`.
# The Sail model leaves 74 functions open (Lean: axioms), and Doppio takes only Lean's own three axioms. So in the export each open function gets a sample
# value (OpenValues.lean) behind `opaque`: the proofs cannot look at the value, so they are the same proofs. What this shows: they are right for these values.
# It does not show that the statements are the ones you want.   DOPPIO: the program, see Testing/comparator/README.md on keep_round1_extras
set -euo pipefail
: "${DOPPIO:?the program checker/bin/doppio}"; H=$(cd "$(dirname "$0")" && pwd); cd "$H/.."; T=$(mktemp -d); trap 'rm -r "$T"' EXIT; [ $# -gt 0 ]
echo "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa  $DOPPIO" | sha256sum -c --quiet
lake env lean -R "$H" -o "$T/OpenValues.olean" "$H/OpenValues.lean" > "$T/log" || { cat "$T/log"; exit 1; }
LEAN_PATH=$(lake env printenv LEAN_PATH):$T "$(lean --print-prefix)/bin/leanexport" OpenValues -- $(seq -f 'OpenValues.v%g' 0 73) "$@" > "$T/a"
python3 "$H/fill.py" "$T/a" "$T/b" "$H/open.txt" | tail -1; rm "$T/a"; python3 "$H/names.py" "$T/b" "$@"; "$DOPPIO" "$T/b"; echo "ok   doppio accepts $*"
