#!/bin/bash
# A3/A4 prelude PROBE (not the gate): re-export the extended TinyG.lean with leanexport (rc3) and run CheckPrelude on it.
# EXPECTED_CONSTS=0 on purpose: acceptance then ends in "FAIL: N constants, expected 0", which reports the new count N.
# Needs the rc3 toolchain, leanexport on PATH and `lake build Joint` in Main/ (same as check_prelude.sh).
set -e
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d)
cp $H/TinyG.lean $T/; ( cd $T && lean -o TinyG.olean TinyG.lean )
R=$(sed -n 4p $T/TinyG.lean | sed 's/.*lean4export TinyG -- //')
LEAN_PATH=$T:$(dirname $(dirname $(readlink -f $(which lean))))/lib/lean leanexport TinyG -- $R > $T/tinyg.ndjson
echo "new tinyg: $(wc -c < $T/tinyg.ndjson) bytes, $(wc -l < $T/tinyg.ndjson) lines, sha256 $(sha256sum $T/tinyg.ndjson | cut -d' ' -f1)"
echo "old tinyg: $(wc -c < $H/tinyg.ndjson) bytes, $(wc -l < $H/tinyg.ndjson) lines"
cp $T/tinyg.ndjson $H/tinyg_divxor.ndjson
cd $H/../../Main
set +e
/usr/bin/time -f "con-leche wall %e s, maxrss %M KB" env TINYG=$H/tinyg_divxor.ndjson EXPECTED_CONSTS=0 lake env lean $H/CheckPrelude.lean
echo "exit $? (expected nonzero: 'FAIL: N constants, expected 0' = ACCEPTED with N constants; anything else = REJECTED/parse/PreOk failure)"
