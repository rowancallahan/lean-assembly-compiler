#!/usr/bin/env bash
# check_prelude437.sh CONLECHE [EXPORTER]: the prelude NanoPrelude.lean, checked by the original con-leche program (github.com/leanprover/con-leche), with this folder's Lean.
# Straight from Lean's compiled file; with EXPORTER (lean4export built with the same Lean) also as an export of the names in NanoPrelude.names, which must have the pinned hash.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH; H=$(cd "$(dirname "$0")" && pwd); cd "$H"; C=$(realpath "$1"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; L=$(lean --print-prefix)/lib/lean
lean -o "$T/NanoPrelude.olean" NanoPrelude.lean > "$T/log" || { cat "$T/log"; exit 1; }
"$C" --olean --search-path="$T:$L" -- NanoPrelude
[ $# -lt 2 ] || { LEAN_PATH=$T:$L "$2" NanoPrelude -- $(cat NanoPrelude.names) > "$T/p.ndjson"; [ "$(sha256sum < "$T/p.ndjson" | cut -d' ' -f1)" = "$(cat NanoPrelude.sha256)" ] || { echo "another export than the pinned one"; exit 1; }; "$C" -- "$T/p.ndjson"; }
