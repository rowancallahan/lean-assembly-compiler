#!/usr/bin/env bash
# check_preludeok437.sh CONLECHE_DIR EXPORTER: `Close.preludeOkB`, the condition of the main theorem, is TRUE on the export of NanoPrelude.lean and FALSE on two damaged ones.
# It guards against an empty theorem.  bridge/ must be built (lake build Bridge.Close.PreludeOk).
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH; H=$(cd "$(dirname "$0")" && pwd); C=$(realpath "$1"); X=$(realpath "$2"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; L=$(cd "$H" && lean --print-prefix)/lib/lean
cd "$H"; lean -o "$T/NanoPrelude.olean" NanoPrelude.lean > "$T/log" || { cat "$T/log"; exit 1; }
LEAN_PATH=$T:$L "$X" NanoPrelude -- $(cat NanoPrelude.names) > "$T/good"
[ "$(sha256sum < "$T/good" | cut -d' ' -f1)" = "$(cat NanoPrelude.sha256)" ] || { echo "another export than the pinned one"; exit 1; }
sed 's/"str":"deq_u64_eq"/"str":"deq_u64_eq2"/' "$T/good" > "$T/bad1"   # a theorem that the bridge uses is missing
sed 's/"str":"bool_sep"/"str":"nanoProg"/' "$T/good" > "$T/bad2"          # a name of the program's kind
cd "$H/../../bridge"
run() { P="$T/$1" lake env lean --tstack=400000 --load-dynlib="$C/.lake/build/lib/libcon_x2dleche_ConLecheNative.so" ../Testing/denotes_real/PreOk437.lean > "$T/$1.out" 2>&1; }
run good && grep -qx preludeOkB "$T/good.out" || { cat "$T/good.out"; echo "FAIL: false on the real prelude"; exit 1; }
for b in bad1 bad2; do
  cmp -s "$T/good" "$T/$b" && { echo "FAIL: $b is not damaged"; exit 1; }
  if run $b; then echo "FAIL: true on $b"; exit 1; fi
  grep -q "error: false: \[" "$T/$b.out" || { cat "$T/$b.out"; echo "FAIL: $b stopped for another reason"; exit 1; }
done
echo "preludeOkB: true on the real prelude, false on two damaged ones"
