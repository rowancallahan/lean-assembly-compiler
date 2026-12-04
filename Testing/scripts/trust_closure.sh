#!/usr/bin/env bash
# trust_closure.sh PKGDIR "IMPORTS" "ROOTS" "STOP" OUT.tsv : run trust_closure.lean in package PKGDIR (`lake env lean`)
# with IMPORTS added to its header. Example (from the repo root):
#   Testing/scripts/trust_closure.sh Main "Joint" "Joint.nano_theorem" "" /tmp/a.tsv
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd)
P=$1 I=$2 ROOTS=$3 STOP=$4 OUT=$(realpath -m "$5")
T=$(mktemp --suffix=.lean)
{ echo "import Lean"; for m in $I; do echo "import $m"; done; grep -v '^import Lean$' "$R/Testing/scripts/trust_closure.lean"; } > "$T"
cd "$R/$P"
TC_ROOTS="$ROOTS" TC_STOP="$STOP" TC_OUT="$OUT" lake env lean "$T"
rm "$T"
