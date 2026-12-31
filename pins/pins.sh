#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# pins.sh KIND: do the main theorems still say what is written here? For check.sh, code/ring3.sh, sand86.sh, change.sh and carry.sh (KIND), which set LEAN_PATH to what they have checked. The proofs are checked there; here is what is proved.
# KIND.names: the theorems, `Module name`. KIND.says: their statements, to read. KIND.defs: a hash of each definition below them. A difference is a mistake, or it is wanted: then PINS=new writes the two files again, and the change can be read in git.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) k=$1; T=$(mktemp -d); trap 'rm -r "${T:?}"' EXIT
lean --run "$H/pins.lean" "$H/$k.names" "$T/says" "$T/defs" > "$T/out"
if [ "${PINS:-}" = new ]; then cp "$T/says" "$H/$k.says"; cp "$T/defs" "$H/$k.defs"; echo "NEW $k: $(cat "$T/out")"; exit 0; fi
for f in says defs; do diff "$H/$k.$f" "$T/$f" > "$T/diff" || { head -c 3000 "$T/diff"; echo "FAIL $k.$f: a main theorem, or a definition below one, is not what is written in pins/"; exit 1; }; done
echo "ok $k: $(cat "$T/out")"
