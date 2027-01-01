#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# real_assumed.sh OUT RUNS NANO SAND86: is what `Believed` (One.lean) says of around.S true of our image? After sandbox/build.sh OUT and test.py, and runs.sh RUNS NANO SAND86. sandbox/assumed.py stops the machine on nine ways into ring 3 and back; real_assumed.lean computes each line of `Handed` and `Taken` on the memory itself, and Assumed.lean proves that these lines are those assumptions. Then four planted mistakes must be noticed.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) U=$(cd "$2/runs" && pwd) N=$(cd "$3" && pwd) R=$(cd "$4" && pwd) D=$(mktemp -d); trap 'rm -r "${D:?}"' EXIT
K=$N/../deps/kraken G=$N/Testing/trialexport; export LEAN_PATH=$U:$R:$G/join/x86/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean
cmp "$H/Assumed.lean" "$U/Assumed.lean"; cp "$H/real_assumed.lean" "$D"; cd "$D"
python3 "$H/../sandbox/assumed.py" "$O" "$D/d" lean --run "$D/real_assumed.lean" 2> err || { tail -4 err; exit 1; }
for p in rip:context cs:ring3 reg:context mark:boss; do
  if PLANT=${p%:*} python3 "$H/../sandbox/assumed.py" "$O" "$D/d" lean --run "$D/real_assumed.lean" > out 2>&1; then echo "FAIL ${p%:*}: nobody has noticed"; exit 1; fi
  grep -q "FAIL not true on this image: .*${p#*:}" out || { tail -5 out; echo "FAIL ${p%:*}: another line than ${p#*:}"; exit 1; }; echo "ok   planted ${p%:*}: $(grep -o 'image: .*' out)"
done
