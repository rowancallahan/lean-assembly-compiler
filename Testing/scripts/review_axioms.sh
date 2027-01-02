#!/usr/bin/env bash
# Pinned axioms of the REVIEW theorems (Nano/Main/REVIEW.lean): extracts every `#print axioms` result, one line per
# theorem, and diffs against Testing/scripts/review_axioms.txt.  Fails loudly on any difference.
# usage: Testing/scripts/review_axioms.sh          (check)
#        Testing/scripts/review_axioms.sh --pin    (rewrite the pinned file; only after an approved change)
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
lake build Nano.Main.REVIEW > /dev/null
GOT=$(lake env lean Nano/Main/REVIEW.lean 2>&1 | tr -d '\n' | grep -o "'[^']*' depends on axioms: \[[^]]*\]\|'[^']*' does not depend on any axioms" | tr -s ' ')
# lines of Testing/scripts/review_axioms.txt starting with '#' are notes: ignored by the check, kept by --pin
if [ "${1:-}" = "--pin" ]; then N=$(grep '^#' Testing/scripts/review_axioms.txt || true); { [ -z "$N" ] || printf '%s\n' "$N"; printf '%s\n' "$GOT"; } > Testing/scripts/review_axioms.txt.new; mv Testing/scripts/review_axioms.txt.new Testing/scripts/review_axioms.txt; echo "pinned $(grep -vc '^#' Testing/scripts/review_axioms.txt) theorems"; exit 0; fi
diff <(grep -v '^#' Testing/scripts/review_axioms.txt) <(printf '%s\n' "$GOT") && echo "OK: $(grep -vc '^#' Testing/scripts/review_axioms.txt) theorems, axioms as pinned"
